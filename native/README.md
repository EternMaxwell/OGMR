# OGMR native library v1.1.0

OGMR exposes a C11 API in [ogmr/ogmr.h](include/ogmr/ogmr.h). Building it requires CMake 3.20 or newer, a 64-bit target, C11 and C++23 compilers, and platform thread support. The default build is static and offline. It includes yyjson and needs neither GoogleTest nor Lean.

Run the commands below from the repository root. A standalone copy of `native/` works too. Use `-S .` from that directory and adjust the other paths accordingly.

## Build and install

```sh
cmake -S native -B native/build/static -DCMAKE_BUILD_TYPE=Release
cmake --build native/build/static --config Release
cmake --install native/build/static --config Release --prefix "$PWD/native/stage/static"
```

Installation copies [`native/LICENSE`](LICENSE) and the bundled yyjson license to `share/licenses/ogmr/` as `LICENSE` and `LICENSE.yyjson`. A standalone native source tree contains both files.

For a shared library, use a separate build directory and prefix. Keeping the prefixes separate avoids a name collision between the static and import libraries on Windows.

```sh
cmake -S native -B native/build/shared -DCMAKE_BUILD_TYPE=Release -DOGMR_BUILD_SHARED=ON -DOGMR_CHECK_EXPORTS=ON
cmake --build native/build/shared --config Release
ctest --test-dir native/build/shared -C Release --output-on-failure
cmake --install native/build/shared --config Release --prefix "$PWD/native/stage/shared"
```

The export test compares all exported names with the 89 functions in the public header. It works without GoogleTest. Use `dumpbin`, `llvm-readobj` or GNU `objdump` for Windows DLLs and `nm` for Linux or macOS libraries.

## Use the library

Set `CMAKE_PREFIX_PATH` to the installed prefix when configuring the application. The package supports compatible 1.x versions and exports one target.

```cmake
project(my_app LANGUAGES C CXX)
find_package(OGMR 1.1 CONFIG REQUIRED)
add_executable(my_app main.c)
target_link_libraries(my_app PRIVATE OGMR::ogmr)
```

Include `<ogmr/ogmr.h>`. The target provides the include directory, thread dependency where needed and `OGMR_STATIC` for static linking. The archive contains every OGMR implementation object, including yyjson. A C application linking it still needs the C++ runtime. Enable CXX in the project and use `set_property(TARGET my_app PROPERTY LINKER_LANGUAGE CXX)` to select the C++ linker driver explicitly. With a manual static link, define `OGMR_STATIC` when compiling and use the C++ driver for the final link.

For an embedded source build, use `add_subdirectory(path/to/native)` in place of `find_package` and link the same target. Installation defaults to off in this case.

Try the [detached C and C++ consumers](tests/consumer) after installation. Change `static` to `shared` in both paths to check the other package.

```sh
cmake -S native/tests/consumer -B native/build/consumer-static -DCMAKE_BUILD_TYPE=Release -DCMAKE_PREFIX_PATH="$PWD/native/stage/static"
cmake --build native/build/consumer-static --config Release
ctest --test-dir native/build/consumer-static -C Release --output-on-failure
```

For shared deployment, ship the runtime library with the application.

- **Windows** — Place `bin/ogmr.dll` beside the executable or add its directory to `PATH`. The consumer project copies it beside each executable.
- **Linux** — Preserve the `libogmr.so.1` soname link. For a sibling `lib/` directory, set the executable's `INSTALL_RPATH` to `$ORIGIN/../lib`.
- **macOS** — Preserve the versioned dylib and its symlinks. Use `@loader_path/../lib` as the executable's `INSTALL_RPATH` for the same layout.

## Adapter specialization

Existing v1.0 global callbacks continue to work with the default strict flags of zero. To specialize dispatch, register IN handlers by measure and OUT handlers by measure and concept. An optional `classifyLocus` callback selects a locus tag. Tag zero matches any locus. Each IN or OUT(concept) channel keeps its open-time handler through close or cancellation. Downstream channels classify the locus they receive. A per-tag merge callback applies when all inputs share the same nonzero tag.

Use `ogmrAdapterValidateGraph` to check coverage and inspect an `OgmrValidationError` before starting a run. Execution creation runs the same check without invoking callbacks. Strict flags restrict fallbacks. `OGMR_ADAPTER_STRICT_LOCUS_TOTAL` requires coverage at tag zero. If a concept has no matching handler at runtime, Core reports `OGMR_DIAGNOSTIC_CODE_UNHANDLED_LOCUS` and routes the amount through REST by default. Select `OGMR_UNHANDLED_LOCUS_POLICY_OUT_NONE` to dissipate it directly.

## Test locally

Single-configuration generators such as Ninja select the configuration at configure time.

```sh
cmake -S native -B native/build/test -G Ninja -DCMAKE_BUILD_TYPE=Release -DOGMR_BUILD_TESTS=ON
cmake --build native/build/test
ctest --test-dir native/build/test --output-on-failure
```

Multi-configuration generators such as Visual Studio and Ninja Multi-Config select it at build, test and install time.

```sh
cmake -S native -B native/build/multi -G "Ninja Multi-Config" -DOGMR_BUILD_TESTS=ON
cmake --build native/build/multi --config Release
ctest --test-dir native/build/multi -C Release --output-on-failure
```

The build compiles the public header as C11 and C++23 in static, import and export modes. CTest discovers individual GoogleTest cases. Oracle-only cases skip by default.

**Offline tests** can use an installed GoogleTest with `-DOGMR_GTEST_PROVIDER=SYSTEM -DOGMR_ALLOW_DOWNLOADS=OFF`. Set `GTest_DIR` or `CMAKE_PREFIX_PATH` if needed. To use a local source checkout, add these options to the test configuration.

```sh
-DOGMR_GTEST_PROVIDER=FETCH -DOGMR_ALLOW_DOWNLOADS=OFF -DFETCHCONTENT_SOURCE_DIR_GOOGLETEST=/absolute/path/to/googletest
```

**AddressSanitizer** is enabled with `-DOGMR_ENABLE_ASAN=ON` in a separate build. Use `RelWithDebInfo` for the timing-sensitive conformance suite. On MSVC, use `-DOGMR_GTEST_PROVIDER=FETCH` or an ASan-compatible GoogleTest installation. Run CTest in a developer shell with the ASan runtime DLL on `PATH`.

## Verification inputs and strict builds

The test process checks `OGMR_VECTORS_DIR` in its environment first, then `OGMR_SPEC_DIR/vectors`, then the configured vector directory. Set the environment variable `OGMR_REQUIRE_VECTORS=1` to fail on missing vectors.

`ogmr_conformance_tests` uses the same oracle mode when run directly or through CTest. CTest preserves the caller's environment. The first applicable setting wins.

1. The runtime environment variable `OGMR_ORACLE_MODE` accepts `OFF`, `AUTO` or `REQUIRED`, case-insensitively.
2. The legacy runtime variable `OGMR_REQUIRE_ORACLE` accepts `1`, `true`, `yes` or `on` for `REQUIRED`. Values `0`, `false`, `no` or `off` keep a compiled default of `OFF` and select `AUTO` otherwise. These values are case-insensitive.
3. CMake compiles the effective mode into `OGMR_ORACLE_MODE_DEFAULT`. This is the configured `OGMR_ORACLE_MODE` (default `OFF`), or `REQUIRED` when `OGMR_STRICT_ORACLE` or `OGMR_STRICT_RELEASE_GATES` is enabled.
4. Builds without a compiled default fall back to `AUTO`.

When oracle checks are enabled, the runtime environment variable `OGMR_VERIFY_EXE` takes precedence over every configured path. A missing file at that path makes the oracle unavailable. If the variable is unset or empty, the test uses the single provider resolved by CMake.

- For a prebuilt oracle, configure with `-DOGMR_ORACLE_MODE=REQUIRED -DOGMR_ORACLE_PROVIDER=PREBUILT -DOGMR_VERIFY_EXE=/absolute/path/to/ogmr_verify`.
- For Lake, use `-DOGMR_ORACLE_MODE=REQUIRED -DOGMR_ORACLE_PROVIDER=LAKE`. This ignores any cached `OGMR_VERIFY_EXE`. The build runs `lake query ogmr_verify` and records the result in `ogmr_verify_path.txt`.
- With the default provider `AUTO`, CMake selects `PREBUILT` when `OGMR_VERIFY_EXE` is set and `LAKE` otherwise.

If the effective build mode is `OFF` or no provider is available in `AUTO` mode, CMake embeds no oracle path. To require an oracle at runtime in such a build, set both `OGMR_ORACLE_MODE=REQUIRED` and `OGMR_VERIFY_EXE` in the environment.

Strict verification requires the Lean project, its pinned toolchain, the specification tree and GoogleTest. It enables warnings as errors, generated-file checks, a required oracle and export verification for shared builds. It leaves the individual cache settings intact.

```sh
cmake -S native -B native/build/strict -DCMAKE_BUILD_TYPE=Release -DOGMR_BUILD_SHARED=ON -DOGMR_BUILD_TESTS=ON -DOGMR_STRICT_RELEASE_GATES=ON
cmake --build native/build/strict --config Release
ctest --test-dir native/build/strict -C Release --output-on-failure
```

To check just the generated specs, header and C ABI checks, configure with `-DOGMR_CHECK_SPECGEN_FRESHNESS=ON` and build `--target ogmr_spec_gen_freshness`. This runs the generator in check-only mode even with tests disabled.

## CMake cache reference

| Option | Default | Effect |
| --- | --- | --- |
| `OGMR_BUILD_SHARED` | `OFF` | Build a shared library. |
| `OGMR_BUILD_TESTS` | `OFF` | Build the C ABI, header and GoogleTest checks. |
| `OGMR_INSTALL` | Top-level `ON`, embedded `OFF` | Install library, header, licenses and CMake package. |
| `OGMR_WARNINGS_AS_ERRORS` | `OFF` | Make compiler warnings fatal on OGMR targets. |
| `OGMR_ENABLE_ASAN` | `OFF` | Instrument OGMR targets with AddressSanitizer. |
| `OGMR_CHECK_EXPORTS` | `OFF` | Register the shared-library export test. |
| `OGMR_CHECK_SPECGEN_FRESHNESS` | `OFF` | Check generated files during the build and in CTest when tests are enabled. |
| `OGMR_STRICT_RELEASE_GATES` | `OFF` | Apply the strict profile. Requires `OGMR_BUILD_TESTS=ON`. |
| `OGMR_STRICT_ORACLE` | `OFF` | Require the differential oracle when building tests. Select `OGMR_ORACLE_PROVIDER=LAKE` to use Lake explicitly. |
| `OGMR_GTEST_PROVIDER` | `AUTO` | Try `SYSTEM` first, then `FETCH` with pinned GoogleTest 1.17.0. |
| `OGMR_ALLOW_DOWNLOADS` | `ON` | Permit a GoogleTest download. This does not configure Lake. |
| `OGMR_ORACLE_MODE` | `OFF` | Disable oracle runs, try an available oracle with `AUTO`, or enforce one with `REQUIRED`. |
| `OGMR_ORACLE_PROVIDER` | `AUTO` | Prefer an explicit `PREBUILT` path, otherwise use `LAKE`. |
| `OGMR_FORMAL_DIR` | `../formal` if it has `lakefile.toml` | Lean project root. |
| `OGMR_SPEC_DIR` | `../spec` if present | Specification root. |
| `OGMR_VECTORS_DIR` | `<OGMR_SPEC_DIR>/vectors` if present | Default test vector root. |
| `OGMR_LAKE_EXE` | Located by `find_program` | Path to Lake. |
| `OGMR_VERIFY_EXE` | Empty | Path to a prebuilt oracle. |

Directory defaults are relative to the native source tree and empty when absent. They are cached on first configuration. Set path overrides explicitly when moving an existing build to different inputs.
