cmake_minimum_required(VERSION 3.20)
project(ogmr_native VERSION 0.8.0 LANGUAGES C CXX)

option(OGMR_BUILD_SHARED "Build ogmr as a shared library (DLL/so/dylib)" OFF)
option(OGMR_BUILD_TESTS  "Build ogmr native GTest suites (unit, spec vectors, C11 ABI, C++23 API)" ON)

# yyjson (pure C, vendored pinned 0.11.1)
add_library(ogmr_yyjson STATIC
    third_party/yyjson/yyjson.c
)
target_include_directories(ogmr_yyjson PUBLIC
    "${CMAKE_CURRENT_SOURCE_DIR}/third_party/yyjson"
)
set_target_properties(ogmr_yyjson PROPERTIES
    C_STANDARD 11
    C_STANDARD_REQUIRED ON
    POSITION_INDEPENDENT_CODE ON
)

set(OGMR_CORE_SOURCES
    src/json_canon.cpp
    src/macro.cpp
    src/lexicon.cpp
    src/resolve.cpp
    src/magic.cpp
    src/canonical.cpp
    src/runtime.cpp
)

# Internal core static library (never exported publicly; linked into ogmr and internal unit/vector tests)
add_library(ogmr_core STATIC ${OGMR_CORE_SOURCES})
target_include_directories(ogmr_core
    PUBLIC
        "${CMAKE_CURRENT_SOURCE_DIR}/src"
        "${CMAKE_CURRENT_SOURCE_DIR}/include"
)
target_link_libraries(ogmr_core PUBLIC ogmr_yyjson)
set_target_properties(ogmr_core PROPERTIES
    CXX_STANDARD 23
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
    POSITION_INDEPENDENT_CODE ON
)

# Public library target: exports ONLY the extern "C" symbols declared in include/ogmr/ogmr.h
if(OGMR_BUILD_SHARED)
    add_library(ogmr SHARED src/api.cpp)
    target_compile_definitions(ogmr
        PUBLIC  OGMR_SHARED_LIBRARY
        PRIVATE OGMR_IMPLEMENTATION
    )
else()
    add_library(ogmr STATIC src/api.cpp)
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
        FetchContent_Declare(
            googletest
            URL https://github.com/google/googletest/archive/refs/tags/v1.17.0.tar.gz
            DOWNLOAD_EXTRACT_TIMESTAMP TRUE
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

    # 1. Internal unit tests (json/sha256, lexicon/macro/resolve, projection/canonical, runtime)
    add_executable(ogmr_unit_tests
        tests/unit_json_sha256.cpp
        tests/unit_lexicon_resolve.cpp
        tests/unit_magic_canonical.cpp
        tests/unit_runtime.cpp
    )
    target_link_libraries(ogmr_unit_tests PRIVATE ogmr_core GTest::gtest_main)
    ogmr_configure_test_target(ogmr_unit_tests)

    # 2. Internal integration / spec conformance tests against spec/vectors/*.json
    add_executable(ogmr_vector_tests
        tests/test_vectors.cpp
    )
    target_link_libraries(ogmr_vector_tests PRIVATE ogmr_core ogmr GTest::gtest_main)
    target_compile_definitions(ogmr_vector_tests PRIVATE
        OGMR_REPO_ROOT="${CMAKE_CURRENT_SOURCE_DIR}/.."
    )
    ogmr_configure_test_target(ogmr_vector_tests)

    # 3. Pure C11 public ABI tests (sees ONLY include/ogmr/ogmr.h, links ONLY public `ogmr`)
    add_executable(ogmr_c_api_tests
        tests/c_api_fixture.c
        tests/test_c_api_gtest.cpp
    )
    target_link_libraries(ogmr_c_api_tests PRIVATE ogmr GTest::gtest_main)
    ogmr_configure_test_target(ogmr_c_api_tests)

    # 4. C++23 header-only public API tests (sees ONLY include/ogmr/ogmr.hpp, links ONLY public `ogmr`)
    add_executable(ogmr_cpp_api_tests
        tests/test_cpp_api.cpp
    )
    target_link_libraries(ogmr_cpp_api_tests PRIVATE ogmr GTest::gtest_main)
    ogmr_configure_test_target(ogmr_cpp_api_tests)
endif()
