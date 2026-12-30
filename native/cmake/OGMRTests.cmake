function(ogmr_find_gtest)
    if(TARGET GTest::gtest_main)
        return()
    endif()
    if(NOT OGMR_GTEST_PROVIDER STREQUAL "FETCH")
        find_package(GTest CONFIG QUIET)
        if(NOT TARGET GTest::gtest_main)
            find_package(GTest QUIET)
        endif()
        if(TARGET GTest::gtest_main)
            return()
        endif()
        if(OGMR_GTEST_PROVIDER STREQUAL "SYSTEM")
            message(FATAL_ERROR "OGMR_GTEST_PROVIDER=SYSTEM requires an installed GTest::gtest_main. Set GTest_DIR or CMAKE_PREFIX_PATH.")
        endif()
    endif()

    if(FETCHCONTENT_SOURCE_DIR_GOOGLETEST)
        if(NOT EXISTS "${FETCHCONTENT_SOURCE_DIR_GOOGLETEST}/CMakeLists.txt")
            message(FATAL_ERROR "FETCHCONTENT_SOURCE_DIR_GOOGLETEST must point to a GoogleTest source tree.")
        endif()
    elseif(NOT OGMR_ALLOW_DOWNLOADS)
        message(FATAL_ERROR
            "OGMR_ALLOW_DOWNLOADS=OFF prevents fetching GoogleTest. Install GoogleTest "
            "or set FETCHCONTENT_SOURCE_DIR_GOOGLETEST to a local GoogleTest checkout.")
    endif()

    include(FetchContent)
    set(gtest_force_shared_crt ON)
    set(BUILD_GMOCK OFF)
    set(INSTALL_GTEST OFF)
    set(timestamp_option)
    if(CMAKE_VERSION VERSION_GREATER_EQUAL 3.24)
        set(timestamp_option DOWNLOAD_EXTRACT_TIMESTAMP FALSE)
    endif()
    FetchContent_Declare(googletest
        URL https://github.com/google/googletest/archive/refs/tags/v1.17.0.tar.gz
        URL_HASH SHA256=65fab701d9829d38cb77c14acdc431d2108bfdbf8979e40eb8ae567edf10b27c
        ${timestamp_option}
    )
    FetchContent_MakeAvailable(googletest)
    # Ensure fetched GoogleTest matches ASan instrumentation across all platforms
    # (prevents MSVC STL annotation mismatches and macOS libc++ container-overflow false positives).
    if(OGMR_ENABLE_ASAN AND TARGET gtest AND TARGET gtest_main)
        ogmr_enable_asan(gtest)
        ogmr_enable_asan(gtest_main)
    endif()
endfunction()
ogmr_find_gtest()
include(GoogleTest)

add_subdirectory(tests/headers)

# Both C translation units check the ABI. Keep /std:c11 and strict prototype
# diagnostics off the C++ executables, even with target-wide VS properties.
add_library(ogmr_abi_checks OBJECT tests/ogmr_abi_check.c tests/c_api_fixture.c)
ogmr_configure_target(ogmr_abi_checks C)
target_link_libraries(ogmr_abi_checks PRIVATE OGMR::ogmr)
target_compile_definitions(ogmr_abi_checks PRIVATE
    OGMR_CMAKE_VERSION_MAJOR=${PROJECT_VERSION_MAJOR}u
    OGMR_CMAKE_VERSION_MINOR=${PROJECT_VERSION_MINOR}u
    OGMR_CMAKE_VERSION_PATCH=${PROJECT_VERSION_PATCH}u
)
if(MSVC)
    target_compile_options(ogmr_abi_checks PRIVATE /WX /we4047 /we4133 /we4028 /we4024 /we4113 /we4255)
    if(CMAKE_C_COMPILER_ID MATCHES "Clang")
        target_compile_options(ogmr_abi_checks PRIVATE /clang:-Werror=strict-prototypes /clang:-Wnewline-eof)
    endif()
else()
    target_compile_options(ogmr_abi_checks PRIVATE
        -Werror -pedantic-errors -Werror=incompatible-pointer-types
        -Werror=int-conversion -Werror=strict-prototypes
    )
    if(CMAKE_C_COMPILER_ID MATCHES "Clang")
        target_compile_options(ogmr_abi_checks PRIVATE -Wnewline-eof)
    endif()
endif()

add_executable(ogmr_c_api_tests tests/test_c_api_gtest.cpp $<TARGET_OBJECTS:ogmr_abi_checks>)
if(TARGET ogmr_spec_gen_freshness)
    add_dependencies(ogmr_c_api_tests ogmr_spec_gen_freshness)
endif()

add_executable(ogmr_conformance_tests
    tests/test_conformance_scenarios.cpp
    tests/test_differential_fuzz.cpp
    tests/support/oracle_process.cpp
)
target_include_directories(ogmr_conformance_tests PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/src")
target_compile_definitions(ogmr_conformance_tests PRIVATE OGMR_ORACLE_MODE_DEFAULT="${OGMR_EFFECTIVE_ORACLE_MODE}")
if(ogmr_resolved_oracle_provider STREQUAL "PREBUILT")
    target_compile_definitions(ogmr_conformance_tests PRIVATE OGMR_VERIFY_EXE_DEFAULT="${OGMR_VERIFY_EXE}")
elseif(ogmr_resolved_oracle_provider STREQUAL "LAKE")
    add_dependencies(ogmr_conformance_tests ogmr_verify_oracle)
    target_compile_definitions(ogmr_conformance_tests PRIVATE OGMR_ORACLE_PATH_FILE="${ogmr_oracle_path_file}")
endif()

foreach(target IN ITEMS ogmr_c_api_tests ogmr_conformance_tests)
    ogmr_configure_target(${target} CXX)
    target_link_libraries(${target} PRIVATE OGMR::ogmr Threads::Threads GTest::gtest_main)
    target_include_directories(${target} PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/tests")
    if(OGMR_VECTORS_DIR)
        target_compile_definitions(${target} PRIVATE OGMR_VECTORS_DIR_DEFAULT="${OGMR_VECTORS_DIR}")
    endif()
    gtest_discover_tests(${target} DISCOVERY_MODE PRE_TEST)
endforeach()
