#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "oracle_process.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <memory>
#include <sstream>
#include <string>
#include <system_error>
#include <vector>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace ogmr_test {

namespace {

std::string pathToUtf8(const std::filesystem::path& p) {
    const std::u8string u8 = p.u8string();
    return std::string(reinterpret_cast<const char*>(u8.data()), u8.size());
}

std::string formatErrorWithStderr(const std::string& baseError, const std::string& stderrText) {
    if (stderrText.empty()) return baseError;
    size_t b = 0u;
    while (b < stderrText.size() &&
           (stderrText[b] == ' ' || stderrText[b] == '\t' ||
            stderrText[b] == '\r' || stderrText[b] == '\n')) {
        ++b;
    }
    size_t e = stderrText.size();
    while (e > b &&
           (stderrText[e - 1u] == ' ' || stderrText[e - 1u] == '\t' ||
            stderrText[e - 1u] == '\r' || stderrText[e - 1u] == '\n')) {
        --e;
    }
    if (e <= b) return baseError;
    constexpr size_t kMaxDiagStderr = 2048u;
    const size_t len = std::min(e - b, kMaxDiagStderr);
    std::string out = baseError + "; stderr: " + stderrText.substr(b, len);
    if (e - b > kMaxDiagStderr) out += " ... (truncated)";
    return out;
}

#ifdef _WIN32

struct UniqueWinHandle {
    HANDLE h = nullptr;
    UniqueWinHandle() = default;
    explicit UniqueWinHandle(HANDLE v) noexcept : h(v) {}
    ~UniqueWinHandle() noexcept { reset(); }
    UniqueWinHandle(const UniqueWinHandle&) = delete;
    UniqueWinHandle& operator=(const UniqueWinHandle&) = delete;
    void reset(HANDLE v = nullptr) noexcept {
        if (h != nullptr && h != INVALID_HANDLE_VALUE) {
            CloseHandle(h);
        }
        h = v;
    }
    HANDLE release() noexcept {
        HANDLE tmp = h;
        h = nullptr;
        return tmp;
    }
    HANDLE get() const noexcept { return h; }
    explicit operator bool() const noexcept {
        return h != nullptr && h != INVALID_HANDLE_VALUE;
    }
};

struct ProcThreadAttrGuard {
    std::vector<uint8_t> storage;
    LPPROC_THREAD_ATTRIBUTE_LIST list = nullptr;
    ~ProcThreadAttrGuard() noexcept {
        if (list != nullptr) DeleteProcThreadAttributeList(list);
    }
    bool init(HANDLE* inheritHandles, DWORD count) {
        SIZE_T sz = 0u;
        InitializeProcThreadAttributeList(nullptr, 1u, 0u, &sz);
        if (sz == 0u) return false;
        storage.resize(sz);
        list = reinterpret_cast<LPPROC_THREAD_ATTRIBUTE_LIST>(storage.data());
        if (!InitializeProcThreadAttributeList(list, 1u, 0u, &sz)) {
            list = nullptr;
            return false;
        }
        return UpdateProcThreadAttribute(
                   list, 0u, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                   inheritHandles, static_cast<SIZE_T>(count) * sizeof(HANDLE),
                   nullptr, nullptr) != FALSE;
    }
};

OracleRunResult runOracleEvalPlatform(const std::filesystem::path& exePath,
                                      const std::string& stdinPayload,
                                      uint32_t timeoutMs,
                                      size_t maxOutputBytes) {
    OracleRunResult res;

    SECURITY_ATTRIBUTES sa{sizeof(SECURITY_ATTRIBUTES), nullptr, TRUE};
    HANDLE rIn = nullptr, wIn = nullptr;
    HANDLE rOut = nullptr, wOut = nullptr;
    HANDLE rErr = nullptr, wErr = nullptr;
    if (!CreatePipe(&rIn, &wIn, &sa, 0u)) {
        res.error = "CreatePipe(stdin) failed";
        return res;
    }
    UniqueWinHandle inRead(rIn), inWrite(wIn);
    if (!CreatePipe(&rOut, &wOut, &sa, 0u)) {
        res.error = "CreatePipe(stdout) failed";
        return res;
    }
    UniqueWinHandle outRead(rOut), outWrite(wOut);
    if (!CreatePipe(&rErr, &wErr, &sa, 0u)) {
        res.error = "CreatePipe(stderr) failed";
        return res;
    }
    UniqueWinHandle errRead(rErr), errWrite(wErr);

    if (!SetHandleInformation(inWrite.get(), HANDLE_FLAG_INHERIT, 0u) ||
        !SetHandleInformation(outRead.get(), HANDLE_FLAG_INHERIT, 0u) ||
        !SetHandleInformation(errRead.get(), HANDLE_FLAG_INHERIT, 0u)) {
        res.error = "SetHandleInformation failed";
        return res;
    }

    UniqueWinHandle job(CreateJobObjectW(nullptr, nullptr));
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli{};
    jeli.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!job || !SetInformationJobObject(job.get(), JobObjectExtendedLimitInformation,
                                         &jeli, sizeof(jeli))) {
        res.error = "CreateJobObjectW / SetInformationJobObject failed";
        return res;
    }

    HANDLE inheritList[3] = {inRead.get(), outWrite.get(), errWrite.get()};
    ProcThreadAttrGuard attrGuard;
    if (!attrGuard.init(inheritList, 3u)) {
        res.error = "InitializeProcThreadAttributeList failed";
        return res;
    }

    STARTUPINFOEXW siEx{};
    siEx.StartupInfo.cb = sizeof(siEx);
    siEx.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    siEx.StartupInfo.hStdInput = inRead.get();
    siEx.StartupInfo.hStdOutput = outWrite.get();
    siEx.StartupInfo.hStdError = errWrite.get();
    siEx.lpAttributeList = attrGuard.list;

    const std::wstring exeW = exePath.wstring();
    std::wstring cmd = L"\"" + exeW + L"\" --eval";
    std::vector<wchar_t> cmdBuf(cmd.begin(), cmd.end());
    cmdBuf.push_back(L'\0');

    PROCESS_INFORMATION pi{};
    const BOOL created = CreateProcessW(
        exeW.c_str(), cmdBuf.data(), nullptr, nullptr, TRUE,
        CREATE_NO_WINDOW | CREATE_SUSPENDED | EXTENDED_STARTUPINFO_PRESENT,
        nullptr, nullptr, &siEx.StartupInfo, &pi);
    inRead.reset();
    outWrite.reset();
    errWrite.reset();
    if (!created) {
        const DWORD lastErr = GetLastError();
        res.error = "CreateProcessW failed for '" + pathToUtf8(exePath) +
                    "' (win32 error " + std::to_string(lastErr) + ")";
        return res;
    }

    UniqueWinHandle childProc(pi.hProcess), childThread(pi.hThread);
    auto killTree = [&]() -> bool {
        if (job) (void)TerminateJobObject(job.get(), 1u);
        (void)TerminateProcess(childProc.get(), 1u);
        return WaitForSingleObject(childProc.get(), 5000u) == WAIT_OBJECT_0;
    };

    if (!AssignProcessToJobObject(job.get(), childProc.get()) ||
        ResumeThread(childThread.get()) == static_cast<DWORD>(-1)) {
        (void)killTree();
        res.error = "AssignProcessToJobObject / ResumeThread failed";
        return res;
    }

    struct WriterState {
        UniqueWinHandle h;
        std::string data;
        std::atomic<bool> stop{false};
        std::atomic<bool> writeFailed{false};
        std::atomic<size_t> bytesWritten{0u};
    };

    std::shared_ptr<WriterState> ws;
    UniqueWinHandle wt;
    bool writerJoined = true;
    if (stdinPayload.empty()) {
        inWrite.reset();
    } else {
        ws = std::make_shared<WriterState>();
        ws->h.reset(inWrite.release());
        ws->data = stdinPayload;
        auto* threadArg = new std::shared_ptr<WriterState>(ws);
        wt.reset(CreateThread(
            nullptr, 0u,
            [](LPVOID p) -> DWORD {
                std::unique_ptr<std::shared_ptr<WriterState>> holder(
                    static_cast<std::shared_ptr<WriterState>*>(p));
                auto& s = **holder;
                for (size_t off = 0u;
                     off < s.data.size() && !s.stop.load(std::memory_order_acquire);) {
                    DWORD written = 0u;
                    const DWORD chunk = static_cast<DWORD>(
                        std::min<size_t>(s.data.size() - off, 32768u));
                    if (!WriteFile(s.h.get(), s.data.data() + off, chunk, &written, nullptr) ||
                        written == 0u) {
                        s.writeFailed.store(true, std::memory_order_release);
                        break;
                    }
                    off += written;
                    s.bytesWritten.store(off, std::memory_order_release);
                }
                s.h.reset();
                return 0u;
            },
            threadArg, 0u, nullptr));
        if (!wt) {
            delete threadArg;
            ws->h.reset();
            (void)killTree();
            res.error = "CreateThread(stdin writer) failed";
            return res;
        }
    }

    char buf[8192];
    const auto deadline =
        std::chrono::steady_clock::now() + std::chrono::milliseconds(timeoutMs);
    bool timedOut = false;
    bool outputCapped = false;
    bool readFailed = false;
    bool outClosed = false;
    bool errClosed = false;
    bool outEof = false;
    bool errEof = false;
    bool childExited = false;
    bool killVerified = true;

    auto drainPipe = [&](UniqueWinHandle& pipeHandle, std::string& dest,
                         bool& closedFlag, bool& eofFlag) -> bool {
        if (closedFlag) return false;
        DWORD avail = 0u;
        if (!PeekNamedPipe(pipeHandle.get(), nullptr, 0u, nullptr, &avail, nullptr)) {
            if (GetLastError() == ERROR_BROKEN_PIPE) {
                eofFlag = true;
            } else {
                readFailed = true;
            }
            closedFlag = true;
            pipeHandle.reset();
            return true;
        }
        if (avail == 0u) return false;
        DWORD nRead = 0u;
        if (!ReadFile(pipeHandle.get(), buf, std::min<DWORD>(avail, sizeof(buf)),
                      &nRead, nullptr)) {
            if (GetLastError() == ERROR_BROKEN_PIPE) {
                eofFlag = true;
            } else {
                readFailed = true;
            }
            closedFlag = true;
            pipeHandle.reset();
            return true;
        }
        if (nRead == 0u) {
            eofFlag = true;
            closedFlag = true;
            pipeHandle.reset();
            return true;
        }
        if (res.stdoutText.size() + res.stderrText.size() + nRead > maxOutputBytes) {
            outputCapped = true;
            killVerified = killTree();
            return true;
        }
        dest.append(buf, nRead);
        return true;
    };

    while (!outClosed || !errClosed) {
        if (std::chrono::steady_clock::now() >= deadline) {
            timedOut = true;
            killVerified = killTree();
            break;
        }
        const bool didOut = drainPipe(outRead, res.stdoutText, outClosed, outEof);
        if (outputCapped || readFailed) break;
        const bool didErr = drainPipe(errRead, res.stderrText, errClosed, errEof);
        if (outputCapped || readFailed) break;
        if (didOut || didErr) continue;

        if (childExited) {
            Sleep(5u);
            continue;
        }
        if (WaitForSingleObject(childProc.get(), 5u) == WAIT_OBJECT_0) {
            childExited = true;
        }
    }
    outRead.reset();
    errRead.reset();

    if (!timedOut && !outputCapped && !childExited) {
        const auto now = std::chrono::steady_clock::now();
        const DWORD remMs = (now < deadline)
            ? static_cast<DWORD>(
                  std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count())
            : 0u;
        if (WaitForSingleObject(childProc.get(), remMs) == WAIT_OBJECT_0) {
            childExited = true;
        } else {
            timedOut = true;
            killVerified = killTree();
        }
    }

    job.reset();

    bool writeFailed = false;
    size_t bytesWritten = 0u;
    if (ws && wt) {
        ws->stop.store(true, std::memory_order_release);
        writerJoined = (WaitForSingleObject(wt.get(), 2000u) == WAIT_OBJECT_0);
        if (!writerJoined) {
            (void)CancelSynchronousIo(wt.get());
            writerJoined = (WaitForSingleObject(wt.get(), 3000u) == WAIT_OBJECT_0);
        }
        wt.reset();
        writeFailed = ws->writeFailed.load(std::memory_order_acquire);
        bytesWritten = ws->bytesWritten.load(std::memory_order_acquire);
    }

    DWORD winExitCode = 1u;
    if (!timedOut && !outputCapped && childExited &&
        GetExitCodeProcess(childProc.get(), &winExitCode)) {
        res.exitCode = static_cast<int>(winExitCode);
    }

    res.ok = !timedOut && !outputCapped && !readFailed && outEof && errEof &&
             killVerified && childExited && writerJoined && !writeFailed &&
             (bytesWritten == stdinPayload.size()) && (res.exitCode == 0);

    if (!res.ok) {
        std::ostringstream msg;
        if (timedOut) {
            msg << "oracle timed out after " << timeoutMs << " ms";
        } else if (outputCapped) {
            msg << "oracle output exceeded cap of " << maxOutputBytes << " bytes";
        } else if (readFailed) {
            msg << "failed reading oracle stdout/stderr pipe";
        } else if (!childExited) {
            msg << "oracle process did not exit cleanly";
        } else if (res.exitCode != 0) {
            msg << "oracle exited with code " << res.exitCode;
        } else if (!writerJoined) {
            msg << "oracle stdin writer thread did not finish cleanly";
        } else if (writeFailed || bytesWritten != stdinPayload.size()) {
            msg << "oracle stdin write incomplete (" << bytesWritten << "/"
                << stdinPayload.size() << " bytes)";
        } else {
            msg << "oracle process I/O terminated abnormally";
        }
        res.error = formatErrorWithStderr(msg.str(), res.stderrText);
    }
    return res;
}

#else

struct UniqueFd {
    int fd = -1;
    UniqueFd() = default;
    explicit UniqueFd(int v) noexcept : fd(v) {}
    ~UniqueFd() noexcept { reset(); }
    UniqueFd(const UniqueFd&) = delete;
    UniqueFd& operator=(const UniqueFd&) = delete;
    void reset(int v = -1) noexcept {
        if (fd >= 0) close(fd);
        fd = v;
    }
    int get() const noexcept { return fd; }
    explicit operator bool() const noexcept { return fd >= 0; }
};

void consumePendingSigPipe(const sigset_t& pipeSet) noexcept {
#if defined(__APPLE__)
    sigset_t pend{};
    if (sigpending(&pend) == 0 && sigismember(&pend, SIGPIPE) == 1) {
        int sig = 0;
        (void)sigwait(&pipeSet, &sig);
    }
#else
    struct timespec zeroTs{0, 0};
    while (sigtimedwait(&pipeSet, nullptr, &zeroTs) < 0 && errno == EINTR) {}
#endif
}

struct ThreadSigPipeGuard {
    sigset_t oldMask{};
    sigset_t pipeSet{};
    bool active = false;
    bool wasPendingBefore = false;
    bool sawEpipe = false;
    bool init() noexcept {
        sigemptyset(&pipeSet);
        sigaddset(&pipeSet, SIGPIPE);
        if (pthread_sigmask(SIG_BLOCK, &pipeSet, &oldMask) != 0) return false;
        sigset_t prePend{};
        if (sigpending(&prePend) != 0 || sigismember(&prePend, SIGPIPE) != 0) {
            wasPendingBefore = true;
        }
        active = true;
        return true;
    }
    ~ThreadSigPipeGuard() noexcept {
        if (!active) return;
        if (sawEpipe && !wasPendingBefore) consumePendingSigPipe(pipeSet);
        (void)pthread_sigmask(SIG_SETMASK, &oldMask, nullptr);
    }
    ThreadSigPipeGuard() = default;
    ThreadSigPipeGuard(const ThreadSigPipeGuard&) = delete;
    ThreadSigPipeGuard& operator=(const ThreadSigPipeGuard&) = delete;
};

OracleRunResult runOracleEvalPlatform(const std::filesystem::path& exePath,
                                      const std::string& stdinPayload,
                                      uint32_t timeoutMs,
                                      size_t maxOutputBytes) {
    OracleRunResult res;

    auto createPipeCloexec = [](UniqueFd& r, UniqueFd& w) noexcept -> bool {
        int fds[2] = {-1, -1};
        if (pipe(fds) != 0) return false;
        auto setClo = [](int fd) noexcept {
            const int fl = fcntl(fd, F_GETFD);
            return fl >= 0 && fcntl(fd, F_SETFD, fl | FD_CLOEXEC) == 0;
        };
        if (!setClo(fds[0]) || !setClo(fds[1])) {
            close(fds[0]);
            close(fds[1]);
            return false;
        }
        r.reset(fds[0]);
        w.reset(fds[1]);
        return true;
    };

    UniqueFd inReadFd, inWriteFd, outReadFd, outWriteFd, errReadFd, errWriteFd;
    if (!createPipeCloexec(inReadFd, inWriteFd) ||
        !createPipeCloexec(outReadFd, outWriteFd) ||
        !createPipeCloexec(errReadFd, errWriteFd)) {
        res.error = "pipe/fcntl(FD_CLOEXEC) failed";
        return res;
    }

    ThreadSigPipeGuard sigPipeGuard;
    if (!sigPipeGuard.init()) {
        res.error = "pthread_sigmask(SIGPIPE) failed";
        return res;
    }

    std::string arg0 = exePath.string();
    char flag[] = "--eval";
    char* argv[] = {arg0.data(), flag, nullptr};
    sigset_t childRestoreMask = sigPipeGuard.oldMask;
    struct sigaction dflPipe{};
    dflPipe.sa_handler = SIG_DFL;
    sigemptyset(&dflPipe.sa_mask);

    const pid_t pid = fork();
    if (pid < 0) {
        res.error = std::string("fork failed: ") + std::strerror(errno);
        return res;
    }
    if (pid == 0) {
        if (setpgid(0, 0) != 0 ||
            sigaction(SIGPIPE, &dflPipe, nullptr) != 0 ||
            sigprocmask(SIG_SETMASK, &childRestoreMask, nullptr) != 0) {
            _exit(126);
        }
        int inRead = inReadFd.get();
        int outWrite = outWriteFd.get();
        int errWrite = errWriteFd.get();
        if (inRead <= STDERR_FILENO &&
            (inRead = fcntl(inRead, F_DUPFD_CLOEXEC, STDERR_FILENO + 1)) < 0) {
            _exit(126);
        }
        if (outWrite <= STDERR_FILENO &&
            (outWrite = fcntl(outWrite, F_DUPFD_CLOEXEC, STDERR_FILENO + 1)) < 0) {
            _exit(126);
        }
        if (errWrite <= STDERR_FILENO &&
            (errWrite = fcntl(errWrite, F_DUPFD_CLOEXEC, STDERR_FILENO + 1)) < 0) {
            _exit(126);
        }
        auto dup2Retry = [](int src, int dst) noexcept {
            for (;;) {
                if (dup2(src, dst) >= 0) return true;
                if (errno != EINTR) return false;
            }
        };
        if (!dup2Retry(inRead, STDIN_FILENO) ||
            !dup2Retry(outWrite, STDOUT_FILENO) ||
            !dup2Retry(errWrite, STDERR_FILENO)) {
            _exit(126);
        }
        if (inRead > STDERR_FILENO) close(inRead);
        if (outWrite > STDERR_FILENO) close(outWrite);
        if (errWrite > STDERR_FILENO) close(errWrite);
        execv(argv[0], argv);
        _exit(127);
    }

    struct PosixChildGuard {
        pid_t pid = -1;
        bool owned = false;
        explicit PosixChildGuard(pid_t p) noexcept : pid(p), owned(p > 0) {}
        bool killAndReap() noexcept {
            if (!owned) return false;
            (void)kill(-pid, SIGKILL);
            (void)kill(pid, SIGKILL);
            const auto killDeadline =
                std::chrono::steady_clock::now() + std::chrono::milliseconds(5000);
            int st = 0;
            for (;;) {
                const pid_t r = waitpid(pid, &st, WNOHANG);
                if (r == pid) {
                    owned = false;
                    return true;
                }
                if (r < 0 && errno != EINTR) {
                    if (errno == ECHILD) owned = false;
                    return false;
                }
                if (std::chrono::steady_clock::now() >= killDeadline) return false;
                poll(nullptr, 0, 5);
            }
        }
        ~PosixChildGuard() noexcept {
            if (owned) (void)killAndReap();
        }
        PosixChildGuard(const PosixChildGuard&) = delete;
        PosixChildGuard& operator=(const PosixChildGuard&) = delete;
    } childGuard(pid);

    inReadFd.reset();
    outWriteFd.reset();
    errWriteFd.reset();
    (void)setpgid(pid, pid);

    auto setNonBlock = [](int fd) noexcept {
        const int fl = fcntl(fd, F_GETFL);
        return fl >= 0 && fcntl(fd, F_SETFL, fl | O_NONBLOCK) == 0;
    };
    if (!setNonBlock(inWriteFd.get()) ||
        !setNonBlock(outReadFd.get()) ||
        !setNonBlock(errReadFd.get())) {
        inWriteFd.reset();
        outReadFd.reset();
        errReadFd.reset();
        (void)childGuard.killAndReap();
        res.error = "fcntl(O_NONBLOCK) failed";
        return res;
    }

    size_t inOff = 0u;
    bool writeFailed = false;
    bool readFailed = false;
    bool outEof = false;
    bool errEof = false;
    bool outputCapped = false;
    bool timedOut = false;
    bool killVerified = true;

    if (stdinPayload.empty()) inWriteFd.reset();
    const auto deadline =
        std::chrono::steady_clock::now() + std::chrono::milliseconds(timeoutMs);
    char buf[8192];

    auto drainFd = [&](UniqueFd& fd, std::string& dest, bool& eofFlag) {
        for (int drainIter = 0; drainIter < 16; ++drainIter) {
            if (std::chrono::steady_clock::now() >= deadline) {
                timedOut = true;
                break;
            }
            const ssize_t nr = read(fd.get(), buf, sizeof(buf));
            if (nr > 0) {
                if (res.stdoutText.size() + res.stderrText.size() +
                        static_cast<size_t>(nr) > maxOutputBytes) {
                    outputCapped = true;
                    fd.reset();
                    break;
                }
                dest.append(buf, static_cast<size_t>(nr));
            } else if (nr == 0) {
                eofFlag = true;
                fd.reset();
                break;
            } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                break;
            } else if (errno != EINTR) {
                readFailed = true;
                fd.reset();
                break;
            }
        }
    };

    while (inWriteFd || outReadFd || errReadFd) {
        const auto now = std::chrono::steady_clock::now();
        if (now >= deadline) {
            timedOut = true;
            break;
        }
        const int remMs = static_cast<int>(std::clamp<int64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count(),
            1, static_cast<int64_t>(INT_MAX)));
        struct pollfd fds[3];
        nfds_t nfds = 0;
        int idxIn = -1, idxOut = -1, idxErr = -1;
        if (inWriteFd) {
            idxIn = static_cast<int>(nfds);
            fds[nfds++] = {inWriteFd.get(), POLLOUT, 0};
        }
        if (outReadFd) {
            idxOut = static_cast<int>(nfds);
            fds[nfds++] = {outReadFd.get(), POLLIN, 0};
        }
        if (errReadFd) {
            idxErr = static_cast<int>(nfds);
            fds[nfds++] = {errReadFd.get(), POLLIN, 0};
        }

        const int pr = poll(fds, nfds, remMs);
        if (pr < 0) {
            if (errno == EINTR) continue;
            readFailed = true;
            break;
        }
        if (pr == 0) {
            timedOut = true;
            break;
        }

        if (idxIn >= 0 && (fds[idxIn].revents & (POLLOUT | POLLERR | POLLHUP | POLLNVAL))) {
            if (fds[idxIn].revents & POLLNVAL) {
                writeFailed = true;
                inWriteFd.reset();
            } else {
                const ssize_t nw = write(
                    inWriteFd.get(), stdinPayload.data() + inOff,
                    std::min<size_t>(stdinPayload.size() - inOff, 32768u));
                if (nw > 0) {
                    inOff += static_cast<size_t>(nw);
                    if (inOff >= stdinPayload.size()) inWriteFd.reset();
                } else if (!(nw < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR))) {
                    if (nw < 0 && errno == EPIPE) sigPipeGuard.sawEpipe = true;
                    writeFailed = true;
                    inWriteFd.reset();
                }
            }
        }
        if (idxOut >= 0 && (fds[idxOut].revents & (POLLIN | POLLERR | POLLHUP | POLLNVAL))) {
            if (fds[idxOut].revents & POLLNVAL) {
                readFailed = true;
                outReadFd.reset();
            } else {
                drainFd(outReadFd, res.stdoutText, outEof);
                if (timedOut || outputCapped) break;
            }
        }
        if (idxErr >= 0 && (fds[idxErr].revents & (POLLIN | POLLERR | POLLHUP | POLLNVAL))) {
            if (fds[idxErr].revents & POLLNVAL) {
                readFailed = true;
                errReadFd.reset();
            } else {
                drainFd(errReadFd, res.stderrText, errEof);
                if (timedOut || outputCapped) break;
            }
        }
    }
    inWriteFd.reset();
    outReadFd.reset();
    errReadFd.reset();

    int status = 0;
    bool childExited = false;
    bool waitFailed = false;
    if (!timedOut && !outputCapped) {
        for (;;) {
            const pid_t r = waitpid(pid, &status, WNOHANG);
            if (r == pid) {
                childExited = true;
                childGuard.owned = false;
                break;
            }
            if (r < 0 && errno != EINTR) {
                waitFailed = true;
                if (errno == ECHILD) childGuard.owned = false;
                break;
            }
            if (std::chrono::steady_clock::now() >= deadline) {
                timedOut = true;
                break;
            }
            poll(nullptr, 0, 5);
        }
    }
    if (childGuard.owned && (timedOut || outputCapped || !childExited)) {
        killVerified = childGuard.killAndReap();
    }
    if (childExited) {
        if (WIFEXITED(status)) {
            res.exitCode = WEXITSTATUS(status);
        } else if (WIFSIGNALED(status)) {
            res.exitCode = 128 + WTERMSIG(status);
        }
    }

    res.ok = !waitFailed && !timedOut && !outputCapped && childExited && killVerified &&
             outEof && errEof && !writeFailed && !readFailed &&
             (inOff == stdinPayload.size()) && WIFEXITED(status) && (WEXITSTATUS(status) == 0);

    if (!res.ok) {
        std::ostringstream msg;
        if (timedOut) {
            msg << "oracle timed out after " << timeoutMs << " ms";
        } else if (outputCapped) {
            msg << "oracle output exceeded cap of " << maxOutputBytes << " bytes";
        } else if (readFailed) {
            msg << "failed reading oracle stdout/stderr pipe";
        } else if (waitFailed || !childExited) {
            msg << "oracle process did not exit cleanly";
        } else if (WIFSIGNALED(status)) {
            msg << "oracle terminated by signal " << WTERMSIG(status);
        } else if (res.exitCode != 0) {
            msg << "oracle exited with code " << res.exitCode;
        } else if (writeFailed || inOff != stdinPayload.size()) {
            msg << "oracle stdin write incomplete (" << inOff << "/"
                << stdinPayload.size() << " bytes)";
        } else {
            msg << "oracle process I/O terminated abnormally";
        }
        res.error = formatErrorWithStderr(msg.str(), res.stderrText);
    }
    return res;
}

#endif

} // namespace

OracleRunResult runOracleEval(const std::filesystem::path& exePath,
                              const std::string& stdinPayload,
                              uint32_t timeoutMs,
                              size_t maxOutputBytes) {
    OracleRunResult res;
    std::error_code ec;
    if (!std::filesystem::is_regular_file(exePath, ec) || ec) {
        res.error = "oracle executable not found or not a regular file: '" +
                    pathToUtf8(exePath) + "'";
        return res;
    }
    return runOracleEvalPlatform(exePath, stdinPayload, timeoutMs, maxOutputBytes);
}

} // namespace ogmr_test
