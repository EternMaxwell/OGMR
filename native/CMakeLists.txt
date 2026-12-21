cmake_minimum_required(VERSION 3.20)
project(ogmr_native VERSION 0.9.0 LANGUAGES C CXX)

option(OGMR_BUILD_SHARED "Build ogmr as a shared library (DLL/so/dylib)" OFF)
option(OGMR_BUILD_TESTS  "Build ogmr native GTest conformance suites (C11 ABI, Gate 4 TCB, Runtime)" ON)

set(OGMR_CORE_SOURCES
    src/lexicon.cpp
    src/graph.cpp
    src/runtime.cpp
    src/runtime_cycle_routing.cpp
    src/runtime_out_channel.cpp
    src/runtime_lif.cpp
)

# Internal core static library (never exported publicly; linked into ogmr)
add_library(ogmr_core STATIC ${OGMR_CORE_SOURCES})
target_include_directories(ogmr_core
    PUBLIC
        "${CMAKE_CURRENT_SOURCE_DIR}/src"
        "${CMAKE_CURRENT_SOURCE_DIR}/include"
)
target_compile_definitions(ogmr_core PRIVATE OGMR_STATIC)
set_target_properties(ogmr_core PROPERTIES
    CXX_STANDARD 23
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
    POSITION_INDEPENDENT_CODE ON
    C_VISIBILITY_PRESET hidden
    CXX_VISIBILITY_PRESET hidden
    VISIBILITY_INLINES_HIDDEN ON
)

# Public library target: exports ONLY the 36 extern "C" symbols declared in include/ogmr/ogmr.h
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
    target_compile_options(ogmr_core PRIVATE /W4 /utf-8 /permissive-)
    target_compile_options(ogmr      PRIVATE /W4 /utf-8 /permissive-)
else()
    target_compile_options(ogmr_core PRIVATE -Wall -Wextra -Wpedantic)
    target_compile_options(ogmr      PRIVATE -Wall -Wextra -Wpedantic)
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
            CXX_STANDARD 23
            CXX_STANDARD_REQUIRED ON
            CXX_EXTENSIONS OFF
        )
        if(MSVC)
            target_compile_options(${target_name} PRIVATE
                $<$<COMPILE_LANGUAGE:CXX>:/W4 /utf-8 /permissive->
                $<$<COMPILE_LANGUAGE:C>:/W4 /utf-8>
            )
        else()
            target_compile_options(${target_name} PRIVATE -Wall -Wextra -Wpedantic)
        endif()
        gtest_discover_tests(${target_name} DISCOVERY_MODE PRE_TEST)
    endfunction()

    # 1. Pure C11 public ABI (including Gate 3A Lean-generated verifier) + Gate 4 TCB host conformance tests
    option(OGMR_CHECK_SPECGEN_FRESHNESS "Verify generated specs and ogmr_abi_check.c against Lean 4 when formal/ and lake are present" ON)
    if(OGMR_CHECK_SPECGEN_FRESHNESS AND EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../formal/lakefile.toml")
        find_program(OGMR_LAKE_EXE lake)
        if(OGMR_LAKE_EXE)
            add_custom_target(ogmr_spec_gen_freshness
                COMMAND "${OGMR_LAKE_EXE}" exe ogmr_spec_gen --check
                    --spec-dir "${CMAKE_CURRENT_SOURCE_DIR}/../spec"
                    --abi-c-out "${CMAKE_CURRENT_SOURCE_DIR}/tests/ogmr_abi_check.c"
                WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/../formal"
                COMMENT "Gate 3A: verifying Lean 4 spec and ogmr_abi_check.c freshness"
            )
            add_test(NAME ogmr_spec_gen_freshness
                COMMAND "${OGMR_LAKE_EXE}" exe ogmr_spec_gen --check
                    --spec-dir "${CMAKE_CURRENT_SOURCE_DIR}/../spec"
                    --abi-c-out "${CMAKE_CURRENT_SOURCE_DIR}/tests/ogmr_abi_check.c"
                WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/../formal"
            )
        endif()
    endif()

    add_executable(ogmr_c_api_tests
        tests/ogmr_abi_check.c
        tests/c_api_fixture.c
        tests/test_c_api_gtest.cpp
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
        tests/test_conformance_rounds_1_6.cpp
        tests/test_conformance_rounds_7_12.cpp
        tests/test_conformance_rounds_13_18.cpp
        tests/test_conformance_round19.cpp
    )
    target_link_libraries(ogmr_conformance_tests PRIVATE ogmr GTest::gtest_main)
    target_include_directories(ogmr_conformance_tests PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/src")
    ogmr_configure_test_target(ogmr_conformance_tests)
endif()
