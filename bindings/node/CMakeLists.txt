cmake_minimum_required(VERSION 3.20)
project(ogmr_node VERSION 1.0.0 LANGUAGES C CXX)

set(OGMR_BUILD_SHARED ON CACHE BOOL "Build ogmr as a shared library for ogmr_node" FORCE)
set(OGMR_BUILD_TESTS OFF CACHE BOOL "Disable native GTest targets when building ogmr_node" FORCE)

add_subdirectory(
    "${CMAKE_CURRENT_SOURCE_DIR}/../../native"
    "${CMAKE_CURRENT_BINARY_DIR}/ogmr_native"
    EXCLUDE_FROM_ALL
)

# Emit ogmr.dll / libogmr directly next to ogmr_node.node so incremental rebuilds of
# native/src/*.cpp never leave a stale copied DLL when ogmr.lib exports are unchanged.
set_target_properties(ogmr PROPERTIES
    RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
    LIBRARY_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
)

add_library(ogmr_node SHARED
    native/ogmr_node.cpp
)

target_link_libraries(ogmr_node PRIVATE ogmr)

set_target_properties(ogmr_node PROPERTIES
    PREFIX ""
    SUFFIX ".node"
    POSITION_INDEPENDENT_CODE ON
    C_VISIBILITY_PRESET hidden
    CXX_VISIBILITY_PRESET hidden
    VISIBILITY_INLINES_HIDDEN ON
    RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
    LIBRARY_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
)

if(MSVC)
    target_compile_options(ogmr_node PRIVATE
        /std:c++latest
        /W4
        /WX
        /utf-8
        /permissive-
        /EHsc
    )
else()
    target_compile_options(ogmr_node PRIVATE
        -std=c++23
        -Wall
        -Wextra
        -Werror
    )
    if(APPLE)
        target_link_options(ogmr_node PRIVATE -undefined dynamic_lookup)
        set_target_properties(ogmr_node PROPERTIES BUILD_RPATH "@loader_path")
    elseif(UNIX)
        set_target_properties(ogmr_node PROPERTIES BUILD_RPATH "$ORIGIN")
    endif()
endif()
