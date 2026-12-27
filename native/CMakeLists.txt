cmake_minimum_required(VERSION 3.20)
project(ogmr_native VERSION 1.0.0 LANGUAGES C CXX)

option(OGMR_BUILD_SHARED "Build ogmr as a shared library (DLL/so/dylib)" OFF)
option(OGMR_BUILD_TESTS  "Build ogmr native GTest conformance suites (C11 ABI, Gate 4 TCB, Runtime)" ON)
option(OGMR_STRICT_RELEASE_GATES "Enforce full release gates (requires OGMR_BUILD_TESTS=ON, formal/, lake, and Gate 3A/B1)" OFF)
option(OGMR_CHECK_SPECGEN_FRESHNESS "Verify generated specs, ogmr.h, and ogmr_abi_check.c against Lean 4 (auto-forced ON in strict release profile)" OFF)

if(OGMR_STRICT_RELEASE_GATES AND NOT OGMR_BUILD_TESTS)
    message(FATAL_ERROR "OGMR_STRICT_RELEASE_GATES=ON requires OGMR_BUILD_TESTS=ON!")
endif()
if(OGMR_STRICT_RELEASE_GATES)
    set(OGMR_EFFECTIVE_SPECGEN_FRESHNESS ON)
else()
    set(OGMR_EFFECTIVE_SPECGEN_FRESHNESS ${OGMR_CHECK_SPECGEN_FRESHNESS})
endif()

set(OGMR_CORE_SOURCES
    src/lexicon.cpp
    src/graph.cpp
    src/runtime.cpp
    src/json.cpp
    third_party/yyjson/yyjson.c
)

# Internal core static library (never exported publicly; linked into ogmr)
add_library(ogmr_core STATIC ${OGMR_CORE_SOURCES})
target_include_directories(ogmr_core
    PUBLIC
        "${CMAKE_CURRENT_SOURCE_DIR}/src"
        "${CMAKE_CURRENT_SOURCE_DIR}/include"
)
target_compile_definitions(ogmr_core PRIVATE OGMR_STATIC "yyjson_api=")
set_target_properties(ogmr_core PROPERTIES
    C_STANDARD 11
    C_STANDARD_REQUIRED ON
    C_EXTENSIONS OFF
    CXX_STANDARD 23
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
    POSITION_INDEPENDENT_CODE ON
    C_VISIBILITY_PRESET hidden
    CXX_VISIBILITY_PRESET hidden
    VISIBILITY_INLINES_HIDDEN ON
)

# Public library target: exports ONLY the 75 extern "C" symbols declared in include/ogmr/ogmr.h
if(OGMR_BUILD_SHARED)
    add_library(ogmr SHARED src/api.cpp)
    target_compile_definitions(ogmr PRIVATE OGMR_EXPORTS)
else()
    add_library(ogmr STATIC src/api.cpp)
    target_compile_definitions(ogmr PUBLIC OGMR_STATIC)
endif()

target_include_directories(ogmr
    PUBLIC
        $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
        $<INSTALL_INTERFACE:include>
)
target_link_libraries(ogmr PRIVATE ogmr_core)
set_target_properties(ogmr PROPERTIES
    CXX_STANDARD 23
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
    POSITION_INDEPENDENT_CODE ON
    C_VISIBILITY_PRESET hidden
    CXX_VISIBILITY_PRESET hidden
    VISIBILITY_INLINES_HIDDEN ON
)

if(MSVC)
    set(OGMR_CXX_WARN_FLAGS /W4 /utf-8 /permissive- /EHsc)
    set(OGMR_C_WARN_FLAGS   /W4 /utf-8)
    if(OGMR_STRICT_RELEASE_GATES)
        list(APPEND OGMR_CXX_WARN_FLAGS /WX)
        list(APPEND OGMR_C_WARN_FLAGS   /WX)
    endif()
    target_compile_options(ogmr_core PRIVATE
        $<$<COMPILE_LANGUAGE:C>:${OGMR_C_WARN_FLAGS}>
        $<$<COMPILE_LANGUAGE:CXX>:${OGMR_CXX_WARN_FLAGS}>
    )
    target_compile_options(ogmr      PRIVATE ${OGMR_CXX_WARN_FLAGS})
else()
    set(OGMR_CXX_WARN_FLAGS -Wall -Wextra -Wpedantic)
    set(OGMR_C_WARN_FLAGS   -Wall -Wextra -Wpedantic)
    if(OGMR_STRICT_RELEASE_GATES)
        list(APPEND OGMR_CXX_WARN_FLAGS -Werror)
        list(APPEND OGMR_C_WARN_FLAGS   -Werror)
    endif()
    target_compile_options(ogmr_core PRIVATE
        $<$<COMPILE_LANGUAGE:C>:${OGMR_C_WARN_FLAGS}>
        $<$<COMPILE_LANGUAGE:CXX>:${OGMR_CXX_WARN_FLAGS}>
    )
    target_compile_options(ogmr      PRIVATE ${OGMR_CXX_WARN_FLAGS})
endif()

if(OGMR_BUILD_TESTS)
    enable_testing()

    find_package(GTest CONFIG QUIET)
    if(NOT GTest_FOUND)
        include(FetchContent)
        set(gtest_force_shared_crt ON CACHE BOOL "" FORCE)
        set(BUILD_GMOCK OFF CACHE BOOL "" FORCE)
        set(INSTALL_GTEST OFF CACHE BOOL "" FORCE)
        set(OGMR_FETCH_TIMESTAMP_ARG)
        if(CMAKE_VERSION VERSION_GREATER_EQUAL "3.24")
            set(OGMR_FETCH_TIMESTAMP_ARG DOWNLOAD_EXTRACT_TIMESTAMP TRUE)
        endif()
        FetchContent_Declare(
            googletest
            URL https://github.com/google/googletest/archive/refs/tags/v1.17.0.tar.gz
            ${OGMR_FETCH_TIMESTAMP_ARG}
        )
        FetchContent_MakeAvailable(googletest)
    endif()

    include(GoogleTest)

    function(ogmr_configure_test_target target_name)
        set_target_properties(${target_name} PROPERTIES
            C_STANDARD 11
            C_STANDARD_REQUIRED ON
            C_EXTENSIONS OFF
            CXX_STANDARD 23
            CXX_STANDARD_REQUIRED ON
            CXX_EXTENSIONS OFF
        )
        if(MSVC)
            target_compile_options(${target_name} PRIVATE
                $<$<COMPILE_LANGUAGE:CXX>:${OGMR_CXX_WARN_FLAGS}>
                $<$<COMPILE_LANGUAGE:C>:${OGMR_C_WARN_FLAGS}>
            )
        else()
            target_compile_options(${target_name} PRIVATE
                $<$<COMPILE_LANGUAGE:CXX>:${OGMR_CXX_WARN_FLAGS}>
                $<$<COMPILE_LANGUAGE:C>:${OGMR_C_WARN_FLAGS}>
            )
        endif()
        if(ARGC GREATER 1)
            gtest_discover_tests(${target_name} DISCOVERY_MODE PRE_TEST PROPERTIES ${ARGN})
        else()
            gtest_discover_tests(${target_name} DISCOVERY_MODE PRE_TEST)
        endif()
    endfunction()

    # 1. Pure C11 public ABI (including Gate 3A Lean-generated ogmr.h & ogmr_abi_check.c) + Gate 4 TCB host conformance tests
    if(OGMR_EFFECTIVE_SPECGEN_FRESHNESS AND EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../formal/lakefile.toml")
        find_program(OGMR_LAKE_EXE lake)
        if(OGMR_LAKE_EXE)
            add_custom_target(ogmr_spec_gen_freshness
                COMMAND "${OGMR_LAKE_EXE}" exe ogmr_spec_gen --check
                    --spec-dir "${CMAKE_CURRENT_SOURCE_DIR}/../spec"
                    --abi-c-out "${CMAKE_CURRENT_SOURCE_DIR}/tests/ogmr_abi_check.c"
                    --ogmr-h "${CMAKE_CURRENT_SOURCE_DIR}/include/ogmr/ogmr.h"
                WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/../formal"
                COMMENT "Gate 3A: verifying Lean 4 generated specs, ogmr.h, and ogmr_abi_check.c freshness"
            )
            add_test(NAME ogmr_spec_gen_freshness
                COMMAND "${OGMR_LAKE_EXE}" exe ogmr_spec_gen --check
                    --spec-dir "${CMAKE_CURRENT_SOURCE_DIR}/../spec"
                    --abi-c-out "${CMAKE_CURRENT_SOURCE_DIR}/tests/ogmr_abi_check.c"
                    --ogmr-h "${CMAKE_CURRENT_SOURCE_DIR}/include/ogmr/ogmr.h"
                WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/../formal"
            )
            # Gate B1 / M6: ensure ogmr_verify differential oracle is always freshly built when lake is present
            add_custom_target(ogmr_verify_oracle
                COMMAND "${OGMR_LAKE_EXE}" build ogmr_verify
                WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/../formal"
                COMMENT "Gate B1: building fresh Lean 4 differential oracle (ogmr_verify)"
            )
        elseif(OGMR_STRICT_RELEASE_GATES)
            message(FATAL_ERROR "OGMR_STRICT_RELEASE_GATES=ON: `lake` not found in PATH!")
        else()
            message(WARNING "OGMR: `lake` not found in PATH; skipping Gate 3A ogmr_spec_gen_freshness and Gate B1 ogmr_verify_oracle targets.")
        endif()
    elseif(OGMR_STRICT_RELEASE_GATES)
        message(FATAL_ERROR "OGMR_STRICT_RELEASE_GATES=ON: formal/lakefile.toml is missing!")
    endif()

    add_executable(ogmr_c_api_tests
        tests/ogmr_abi_check.c
        tests/c_api_fixture.c
        tests/test_c_api_gtest.cpp
    )
    target_compile_definitions(ogmr_c_api_tests PRIVATE
        OGMR_CMAKE_VERSION_MAJOR=${PROJECT_VERSION_MAJOR}u
        OGMR_CMAKE_VERSION_MINOR=${PROJECT_VERSION_MINOR}u
        OGMR_CMAKE_VERSION_PATCH=${PROJECT_VERSION_PATCH}u
    )
    if(TARGET ogmr_spec_gen_freshness)
        add_dependencies(ogmr_c_api_tests ogmr_spec_gen_freshness)
    endif()
    if(MSVC)
        # Gate 3A: make pointer/signature/type/missing-prototype incompatibilities fatal errors on MSVC and clang-cl
        set(OGMR_ABI_CHECK_MSVC_FLAGS "/WX;/we4047;/we4133;/we4028;/we4024;/we4113;/we4255")
        if(CMAKE_C_COMPILER_ID MATCHES "Clang")
            list(APPEND OGMR_ABI_CHECK_MSVC_FLAGS "/clang:-Werror=strict-prototypes" "/clang:-Wnewline-eof")
        endif()
        set_source_files_properties(tests/ogmr_abi_check.c PROPERTIES
            COMPILE_OPTIONS "${OGMR_ABI_CHECK_MSVC_FLAGS}"
        )
    else()
        set(OGMR_ABI_CHECK_FLAGS "-Werror;-pedantic-errors;-Werror=incompatible-pointer-types;-Werror=int-conversion;-Werror=strict-prototypes")
        if(CMAKE_C_COMPILER_ID MATCHES "Clang")
            list(APPEND OGMR_ABI_CHECK_FLAGS "-Wnewline-eof")
        endif()
        set_source_files_properties(tests/ogmr_abi_check.c PROPERTIES
            COMPILE_OPTIONS "${OGMR_ABI_CHECK_FLAGS}"
        )
    endif()
    target_link_libraries(ogmr_c_api_tests PRIVATE ogmr GTest::gtest_main)
    ogmr_configure_test_target(ogmr_c_api_tests)

    # 2. Lean-oracle differential runtime & authoring conformance tests
    add_executable(ogmr_conformance_tests
        tests/test_conformance_scenarios.cpp
        tests/test_differential_fuzz.cpp
    )
    if(TARGET ogmr_verify_oracle)
        add_dependencies(ogmr_conformance_tests ogmr_verify_oracle)
    endif()
    target_link_libraries(ogmr_conformance_tests PRIVATE ogmr GTest::gtest_main)
    target_include_directories(ogmr_conformance_tests PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/src")
    target_compile_definitions(ogmr_conformance_tests PRIVATE
        OGMR_VERIFY_EXE_PATH="${CMAKE_CURRENT_SOURCE_DIR}/../formal/.lake/build/bin/ogmr_verify${CMAKE_EXECUTABLE_SUFFIX}"
    )
    if(TARGET ogmr_verify_oracle)
        ogmr_configure_test_target(ogmr_conformance_tests ENVIRONMENT "OGMR_REQUIRE_ORACLE=1")
    else()
        ogmr_configure_test_target(ogmr_conformance_tests)
    endif()
endif()
