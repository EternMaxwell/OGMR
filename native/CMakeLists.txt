cmake_minimum_required(VERSION 3.20)
if(POLICY CMP0184)
    cmake_policy(SET CMP0184 NEW) # Per-target MSVC runtime checks for ASan.
endif()
project(ogmr_native VERSION 1.0.0 LANGUAGES C CXX)

if(NOT CMAKE_SIZEOF_VOID_P EQUAL 8)
    message(FATAL_ERROR "OGMR requires a 64-bit target. Select a 64-bit toolchain or use -A x64 with Visual Studio.")
endif()

include(cmake/OGMROptions.cmake)
option(OGMR_STRICT_ORACLE "Require the differential oracle in native tests" OFF)
if(OGMR_STRICT_ORACLE)
    set(OGMR_EFFECTIVE_ORACLE_MODE REQUIRED)
endif()
find_package(Threads REQUIRED)

function(ogmr_enable_asan target)
    if(NOT OGMR_ENABLE_ASAN)
        return()
    endif()
    if(MSVC)
        set_property(TARGET ${target} PROPERTY MSVC_RUNTIME_CHECKS "")
        target_compile_options(${target} PRIVATE /fsanitize=address)
        set(link_flag /INCREMENTAL:NO)
    else()
        target_compile_options(${target} PRIVATE -fsanitize=address -fno-omit-frame-pointer)
        set(link_flag -fsanitize=address)
    endif()
    get_target_property(type ${target} TYPE)
    if(type STREQUAL "STATIC_LIBRARY")
        # The final executable links the runtime for an instrumented archive.
        target_link_options(${target} INTERFACE "${link_flag}")
    elseif(NOT type STREQUAL "OBJECT_LIBRARY")
        target_link_options(${target} PRIVATE "${link_flag}")
    endif()
endfunction()

# Each target uses one compiler language, including on Visual Studio generators.
function(ogmr_configure_target target language)
    if(language STREQUAL "C")
        set(standard 11)
    else()
        set(standard 23)
    endif()
    set_target_properties(${target} PROPERTIES
        ${language}_STANDARD ${standard}
        ${language}_STANDARD_REQUIRED ON
        ${language}_EXTENSIONS OFF
    )
    if(MSVC)
        target_compile_options(${target} PRIVATE /W4 /utf-8)
        if(language STREQUAL "CXX")
            target_compile_options(${target} PRIVATE /permissive- /EHsc)
        endif()
        if(OGMR_WARNINGS_AS_ERRORS)
            target_compile_options(${target} PRIVATE /WX)
        endif()
    else()
        target_compile_options(${target} PRIVATE -Wall -Wextra -Wpedantic)
        if(OGMR_WARNINGS_AS_ERRORS)
            target_compile_options(${target} PRIVATE -Werror)
        endif()
    endif()

    ogmr_enable_asan(${target})
endfunction()

add_library(ogmr_core_objects OBJECT
    src/adapter.cpp
    src/lexicon.cpp
    src/graph.cpp
    src/runtime.cpp
    src/json.cpp
)
ogmr_configure_target(ogmr_core_objects CXX)
target_include_directories(ogmr_core_objects PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/include")
target_compile_definitions(ogmr_core_objects PRIVATE OGMR_STATIC "yyjson_api=")
target_link_libraries(ogmr_core_objects PRIVATE Threads::Threads)

add_library(ogmr_yyjson_objects OBJECT third_party/yyjson/yyjson.c)
ogmr_configure_target(ogmr_yyjson_objects C)
target_compile_definitions(ogmr_yyjson_objects PRIVATE "yyjson_api=")

if(OGMR_BUILD_SHARED)
    add_library(ogmr SHARED src/api.cpp)
    target_compile_definitions(ogmr PRIVATE OGMR_EXPORTS)
    set_target_properties(ogmr PROPERTIES
        VERSION "${PROJECT_VERSION}"
        SOVERSION "${PROJECT_VERSION_MAJOR}"
        WINDOWS_EXPORT_ALL_SYMBOLS OFF
    )
    # Also hide weak symbols from C++ standard library template instantiations.
    if(APPLE)
        target_link_options(ogmr PRIVATE "LINKER:-exported_symbol,_ogmr*")
    elseif(CMAKE_EXECUTABLE_FORMAT STREQUAL "ELF")
        set(export_map "${CMAKE_CURRENT_SOURCE_DIR}/cmake/ogmr.map")
        target_link_options(ogmr PRIVATE "LINKER:--version-script=${export_map}")
        set_property(TARGET ogmr APPEND PROPERTY LINK_DEPENDS "${export_map}")
    endif()
else()
    add_library(ogmr STATIC src/api.cpp)
    target_compile_definitions(ogmr PUBLIC OGMR_STATIC)
endif()
add_library(OGMR::ogmr ALIAS ogmr)
ogmr_configure_target(ogmr CXX)
target_sources(ogmr PRIVATE
    $<TARGET_OBJECTS:ogmr_core_objects>
    $<TARGET_OBJECTS:ogmr_yyjson_objects>
)
set_target_properties(ogmr ogmr_core_objects ogmr_yyjson_objects PROPERTIES
    POSITION_INDEPENDENT_CODE ON
    C_VISIBILITY_PRESET hidden
    CXX_VISIBILITY_PRESET hidden
    VISIBILITY_INLINES_HIDDEN ON
)
target_include_directories(ogmr PUBLIC "$<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>")
target_link_libraries(ogmr PRIVATE Threads::Threads)

if(OGMR_INSTALL)
    include(cmake/OGMRInstall.cmake)
endif()

if(OGMR_BUILD_TESTS OR (OGMR_CHECK_EXPORTS AND OGMR_BUILD_SHARED))
    enable_testing()
endif()
include(cmake/OGMRVerification.cmake)
if(OGMR_BUILD_TESTS)
    include(cmake/OGMRTests.cmake)
    target_sources(ogmr_conformance_tests PRIVATE tests/test_adapter_specialization.cpp)
endif()
