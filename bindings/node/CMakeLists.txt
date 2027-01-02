cmake_minimum_required(VERSION 3.20)
project(ogmr_node VERSION 1.1.0 LANGUAGES C CXX)

# --------------------------------------------------------------------------- #
# 1. Platform Tag Detection & Public Cache Options                            #
# --------------------------------------------------------------------------- #

function(_ogmr_detect_platform_tag out_var)
    if(WIN32)
        set(_os "win32")
        if(MSVC_CXX_ARCHITECTURE_ID)
            set(_raw_arch "${MSVC_CXX_ARCHITECTURE_ID}")
        elseif(CMAKE_VS_PLATFORM_NAME)
            set(_raw_arch "${CMAKE_VS_PLATFORM_NAME}")
        elseif(CMAKE_GENERATOR_PLATFORM)
            set(_raw_arch "${CMAKE_GENERATOR_PLATFORM}")
        else()
            set(_raw_arch "${CMAKE_SYSTEM_PROCESSOR}")
        endif()
    elseif(APPLE)
        set(_os "darwin")
        list(LENGTH CMAKE_OSX_ARCHITECTURES _osx_arch_count)
        if(_osx_arch_count EQUAL 1)
            set(_raw_arch "${CMAKE_OSX_ARCHITECTURES}")
        else()
            set(_raw_arch "${CMAKE_SYSTEM_PROCESSOR}")
        endif()
    elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux")
        set(_os "linux")
        set(_raw_arch "${CMAKE_SYSTEM_PROCESSOR}")
    else()
        string(TOLOWER "${CMAKE_SYSTEM_NAME}" _os)
        set(_raw_arch "${CMAKE_SYSTEM_PROCESSOR}")
    endif()

    string(TOLOWER "${_raw_arch}" _arch_lc)
    if(_arch_lc MATCHES "^(x86_64|amd64|x64)$")
        if(WIN32 AND CMAKE_SIZEOF_VOID_P EQUAL 4)
            set(_arch "ia32")
        else()
            set(_arch "x64")
        endif()
    elseif(_arch_lc MATCHES "^(aarch64|arm64|armv8.*)$")
        set(_arch "arm64")
    elseif(_arch_lc MATCHES "^(i[3-6]86|x86|win32|ia32)$")
        set(_arch "ia32")
    elseif(_arch_lc MATCHES "^(arm|armv7.*)$")
        set(_arch "arm")
    elseif(_arch_lc MATCHES "^(ppc64le|powerpc64le)$")
        set(_arch "ppc64")
    elseif(_arch_lc STREQUAL "s390x")
        set(_arch "s390x")
    elseif(_arch_lc STREQUAL "riscv64")
        set(_arch "riscv64")
    elseif(_arch_lc)
        set(_arch "${_arch_lc}")
    else()
        set(_arch "unknown")
    endif()

    if(_os STREQUAL "linux")
        set(_libc "gnu")
        execute_process(
            COMMAND ldd --version
            RESULT_VARIABLE _ldd_rc
            OUTPUT_VARIABLE _ldd_out
            ERROR_VARIABLE _ldd_err
            OUTPUT_STRIP_TRAILING_WHITESPACE
            ERROR_STRIP_TRAILING_WHITESPACE
        )
        string(TOLOWER "${_ldd_out}\n${_ldd_err}" _ldd_combined)
        if(_ldd_combined MATCHES "musl")
            set(_libc "musl")
        elseif(NOT _ldd_rc EQUAL 0 AND EXISTS "/etc/alpine-release")
            set(_libc "musl")
        endif()
        set(${out_var} "${_os}-${_arch}-${_libc}" PARENT_SCOPE)
    else()
        set(${out_var} "${_os}-${_arch}" PARENT_SCOPE)
    endif()
endfunction()

_ogmr_detect_platform_tag(_ogmr_default_platform_tag)

set(OGMR_NODE_PROVIDER "AUTO" CACHE STRING
    "Provider for the OGMR native library: AUTO, SOURCE, PACKAGE, or EXISTING")
set_property(CACHE OGMR_NODE_PROVIDER PROPERTY STRINGS AUTO SOURCE PACKAGE EXISTING)

set(OGMR_NATIVE_SOURCE_DIR "" CACHE PATH
    "Path to the OGMR native source directory (used in SOURCE or AUTO mode)")

set(OGMR_NODE_LINKAGE "AUTO" CACHE STRING
    "Linkage for OGMR native library: AUTO, STATIC, or SHARED (defaults to SHARED in SOURCE mode)")
set_property(CACHE OGMR_NODE_LINKAGE PROPERTY STRINGS AUTO STATIC SHARED)

option(OGMR_NODE_WARNINGS_AS_ERRORS
    "Treat compiler warnings as errors when building ogmr_node" OFF)

set(OGMR_NODE_PLATFORM_TAG "${_ogmr_default_platform_tag}" CACHE STRING
    "Platform staging tag under prebuilds/<tag> (e.g. win32-x64, darwin-arm64, linux-x64-gnu)")

string(TOUPPER "${OGMR_NODE_PROVIDER}" _ogmr_provider_req)
if(NOT _ogmr_provider_req MATCHES "^(AUTO|SOURCE|PACKAGE|EXISTING)$")
    message(FATAL_ERROR
        "Invalid OGMR_NODE_PROVIDER='${OGMR_NODE_PROVIDER}'. "
        "Expected one of: AUTO, SOURCE, PACKAGE, EXISTING.")
endif()

string(TOUPPER "${OGMR_NODE_LINKAGE}" _ogmr_linkage_req)
if(NOT _ogmr_linkage_req MATCHES "^(AUTO|STATIC|SHARED)$")
    message(FATAL_ERROR
        "Invalid OGMR_NODE_LINKAGE='${OGMR_NODE_LINKAGE}'. "
        "Expected one of: AUTO, STATIC, SHARED.")
endif()

if(NOT OGMR_NODE_PLATFORM_TAG
   OR NOT OGMR_NODE_PLATFORM_TAG MATCHES "^[A-Za-z0-9][A-Za-z0-9._-]*$"
   OR OGMR_NODE_PLATFORM_TAG MATCHES "\\.\\.")
    message(FATAL_ERROR
        "Invalid OGMR_NODE_PLATFORM_TAG='${OGMR_NODE_PLATFORM_TAG}'. "
        "Must match ^[A-Za-z0-9][A-Za-z0-9._-]*$ and must not contain '..' "
        "(auto-detected default: '${_ogmr_default_platform_tag}').")
endif()

if(NOT "${CMAKE_INSTALL_MODE}" STREQUAL "" AND NOT "${CMAKE_INSTALL_MODE}" STREQUAL "COPY")
    message(FATAL_ERROR
        "OGMR Node prebuild staging requires real files (npm excludes symlinks); "
        "unset CMAKE_INSTALL_MODE or set CMAKE_INSTALL_MODE=COPY (got '${CMAKE_INSTALL_MODE}').")
endif()
if(NOT "$ENV{CMAKE_INSTALL_MODE}" STREQUAL "" AND NOT "$ENV{CMAKE_INSTALL_MODE}" STREQUAL "COPY")
    message(FATAL_ERROR
        "OGMR Node prebuild staging requires real files (npm excludes symlinks); "
        "unset CMAKE_INSTALL_MODE or set CMAKE_INSTALL_MODE=COPY (got '$ENV{CMAKE_INSTALL_MODE}').")
endif()

# --------------------------------------------------------------------------- #
# 2. Provider Resolution (Explicit Modes Never Silently Fall Back)            #
# --------------------------------------------------------------------------- #

set(_ogmr_default_native_dir "${CMAKE_CURRENT_SOURCE_DIR}/../../native")
set(_ogmr_resolved_provider "")

if(_ogmr_provider_req STREQUAL "AUTO")
    if(TARGET OGMR::ogmr OR TARGET ogmr)
        set(_ogmr_resolved_provider "EXISTING")
    elseif(OGMR_NATIVE_SOURCE_DIR)
        set(_ogmr_resolved_provider "SOURCE")
    else()
        if(OGMR_DIR
           OR NOT "$ENV{OGMR_DIR}" STREQUAL ""
           OR CMAKE_PREFIX_PATH
           OR NOT "$ENV{CMAKE_PREFIX_PATH}" STREQUAL "")
            find_package(OGMR 1.1 CONFIG QUIET)
            if(OGMR_FOUND)
                set(_ogmr_resolved_provider "PACKAGE")
            endif()
        endif()
        if(NOT _ogmr_resolved_provider)
            if(EXISTS "${_ogmr_default_native_dir}/CMakeLists.txt")
                set(_ogmr_resolved_provider "SOURCE")
            else()
                set(_ogmr_resolved_provider "PACKAGE")
            endif()
        endif()
    endif()
else()
    set(_ogmr_resolved_provider "${_ogmr_provider_req}")
endif()

if(_ogmr_resolved_provider STREQUAL "EXISTING")
    if(TARGET OGMR::ogmr)
        set(OGMR_NODE_TARGET OGMR::ogmr)
    elseif(TARGET ogmr)
        set(OGMR_NODE_TARGET ogmr)
    else()
        message(FATAL_ERROR
            "OGMR_NODE_PROVIDER=EXISTING requires an already-defined target "
            "'OGMR::ogmr' or 'ogmr' in the current CMake build.")
    endif()
elseif(_ogmr_resolved_provider STREQUAL "PACKAGE")
    if(NOT OGMR_FOUND)
        find_package(OGMR 1.1 CONFIG REQUIRED)
    endif()
    if(NOT TARGET OGMR::ogmr)
        message(FATAL_ERROR
            "find_package(OGMR 1.1 CONFIG) succeeded but did not define target 'OGMR::ogmr'.")
    endif()
    set(OGMR_NODE_TARGET OGMR::ogmr)
elseif(_ogmr_resolved_provider STREQUAL "SOURCE")
    if(OGMR_NATIVE_SOURCE_DIR)
        set(_ogmr_native_src "${OGMR_NATIVE_SOURCE_DIR}")
    else()
        set(_ogmr_native_src "${_ogmr_default_native_dir}")
    endif()
    if(NOT EXISTS "${_ogmr_native_src}/CMakeLists.txt")
        message(FATAL_ERROR
            "OGMR_NODE_PROVIDER=SOURCE could not find native CMakeLists.txt at '${_ogmr_native_src}'. "
            "Set OGMR_NATIVE_SOURCE_DIR or use OGMR_NODE_PROVIDER=PACKAGE.")
    endif()

    if(_ogmr_linkage_req STREQUAL "STATIC")
        set(_ogmr_source_shared OFF)
    else()
        set(_ogmr_source_shared ON)
    endif()

    # Use ordinary scoped variables (CMP0077 NEW) without polluting parent cache.
    set(OGMR_BUILD_SHARED ${_ogmr_source_shared})
    set(OGMR_BUILD_TESTS OFF)
    set(OGMR_INSTALL OFF)

    add_subdirectory(
        "${_ogmr_native_src}"
        "${CMAKE_CURRENT_BINARY_DIR}/ogmr_native"
        EXCLUDE_FROM_ALL
    )

    if(TARGET OGMR::ogmr)
        set(OGMR_NODE_TARGET OGMR::ogmr)
    elseif(TARGET ogmr)
        set(OGMR_NODE_TARGET ogmr)
    else()
        message(FATAL_ERROR
            "Subdirectory '${_ogmr_native_src}' did not define target 'OGMR::ogmr' or 'ogmr'.")
    endif()
endif()

get_target_property(_ogmr_aliased "${OGMR_NODE_TARGET}" ALIASED_TARGET)
if(_ogmr_aliased)
    set(_ogmr_real_target "${_ogmr_aliased}")
else()
    set(_ogmr_real_target "${OGMR_NODE_TARGET}")
endif()
get_target_property(_ogmr_target_type "${_ogmr_real_target}" TYPE)

if(_ogmr_linkage_req STREQUAL "STATIC" AND _ogmr_target_type STREQUAL "SHARED_LIBRARY")
    message(FATAL_ERROR
        "OGMR_NODE_LINKAGE=STATIC requested, but '${OGMR_NODE_TARGET}' is a SHARED_LIBRARY.")
elseif(_ogmr_linkage_req STREQUAL "SHARED" AND _ogmr_target_type STREQUAL "STATIC_LIBRARY")
    message(FATAL_ERROR
        "OGMR_NODE_LINKAGE=SHARED requested, but '${OGMR_NODE_TARGET}' is a STATIC_LIBRARY.")
endif()

# Co-locate build-tree companion shared library beside ogmr_node.node.
if(_ogmr_resolved_provider STREQUAL "SOURCE" AND _ogmr_target_type STREQUAL "SHARED_LIBRARY")
    set_target_properties(${_ogmr_real_target} PROPERTIES
        RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
        LIBRARY_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
    )
endif()

# --------------------------------------------------------------------------- #
# 3. Node-API MODULE Addon Target                                             #
# --------------------------------------------------------------------------- #

add_library(ogmr_node MODULE
    native/ogmr_node.cpp
)

target_link_libraries(ogmr_node PRIVATE ${OGMR_NODE_TARGET})

# On Windows shared PACKAGE/EXISTING builds, refresh companion ogmr.dll beside
# ogmr_node.node in the build tree on every build so build manifests stay usable.
if(WIN32 AND _ogmr_target_type STREQUAL "SHARED_LIBRARY" AND NOT _ogmr_resolved_provider STREQUAL "SOURCE")
    add_custom_target(ogmr_node_stage_runtime
        COMMAND "${CMAKE_COMMAND}" -E make_directory "$<TARGET_FILE_DIR:ogmr_node>"
        COMMAND "${CMAKE_COMMAND}" -E copy_if_different
            "$<TARGET_FILE:${OGMR_NODE_TARGET}>"
            "$<TARGET_FILE_DIR:ogmr_node>/$<TARGET_FILE_NAME:${OGMR_NODE_TARGET}>"
        COMMENT "Staging companion runtime library beside ogmr_node.node"
        VERBATIM
    )
    get_target_property(_ogmr_target_imported "${_ogmr_real_target}" IMPORTED)
    if(NOT _ogmr_target_imported)
        add_dependencies(ogmr_node_stage_runtime "${_ogmr_real_target}")
    endif()
    add_dependencies(ogmr_node ogmr_node_stage_runtime)
endif()

set_target_properties(ogmr_node PROPERTIES
    CXX_STANDARD 23
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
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
    target_compile_options(ogmr_node PRIVATE /W4 /utf-8 /permissive- /EHsc)
    if(OGMR_NODE_WARNINGS_AS_ERRORS)
        target_compile_options(ogmr_node PRIVATE /WX)
    endif()
else()
    target_compile_options(ogmr_node PRIVATE -Wall -Wextra)
    if(OGMR_NODE_WARNINGS_AS_ERRORS)
        target_compile_options(ogmr_node PRIVATE -Werror)
    endif()
endif()

if(APPLE)
    target_link_options(ogmr_node PRIVATE -undefined dynamic_lookup)
    set_target_properties(ogmr_node PROPERTIES
        BUILD_RPATH "@loader_path"
        INSTALL_RPATH "@loader_path"
    )
elseif(UNIX)
    set_target_properties(ogmr_node PROPERTIES
        BUILD_RPATH "$ORIGIN"
        BUILD_RPATH_USE_ORIGIN ON
        INSTALL_RPATH "$ORIGIN"
    )
endif()

# --------------------------------------------------------------------------- #
# 4. Per-Config Build Manifest & Deterministic Staging Install                #
# --------------------------------------------------------------------------- #

string(REPLACE "\\" "\\\\" _ogmr_platform_tag_json "${OGMR_NODE_PLATFORM_TAG}")
string(REPLACE "\"" "\\\"" _ogmr_platform_tag_json "${_ogmr_platform_tag_json}")

file(GENERATE
    OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/ogmr-node-$<IF:$<BOOL:$<CONFIG>>,$<CONFIG>,default>.json"
    CONTENT "{\"addon\":\"$<TARGET_FILE:ogmr_node>\",\"platform\":\"${_ogmr_platform_tag_json}\",\"config\":\"$<CONFIG>\"}\n"
)

set(_ogmr_stage_dir "prebuilds/${OGMR_NODE_PLATFORM_TAG}")

if(_ogmr_target_type STREQUAL "SHARED_LIBRARY")
    set(_ogmr_check_companion ON)
    set(_ogmr_companion_genex "$<TARGET_FILE:${OGMR_NODE_TARGET}>")
else()
    set(_ogmr_check_companion OFF)
    set(_ogmr_companion_genex "")
endif()

# 4a. Initialize per-install preflight sentinel (unconditional).
install(CODE "set(_ogmr_preflight_ok OFF)")

# 4b. Single config-guarded preflight validation, physical containment check, and cleanup.
#     Referencing $<TARGET_FILE:ogmr_node> ensures CMake places validation and cleanup inside
#     the exact same CMAKE_INSTALL_CONFIG_NAME guard, so unrecognized configs never clean.
install(CODE "
    if(NOT \"\${CMAKE_INSTALL_MODE}\" STREQUAL \"\" AND NOT \"\${CMAKE_INSTALL_MODE}\" STREQUAL \"COPY\")
        message(FATAL_ERROR
            \"OGMR Node prebuild staging requires real files (npm excludes symlinks); \"
            \"unset CMAKE_INSTALL_MODE or set CMAKE_INSTALL_MODE=COPY (got '\${CMAKE_INSTALL_MODE}').\")
    endif()
    if(NOT \"\$ENV{CMAKE_INSTALL_MODE}\" STREQUAL \"\" AND NOT \"\$ENV{CMAKE_INSTALL_MODE}\" STREQUAL \"COPY\")
        message(FATAL_ERROR
            \"OGMR Node prebuild staging requires real files (npm excludes symlinks); \"
            \"unset CMAKE_INSTALL_MODE or set CMAKE_INSTALL_MODE=COPY (got '\$ENV{CMAKE_INSTALL_MODE}').\")
    endif()

    set(_ogmr_addon_src \"$<TARGET_FILE:ogmr_node>\")
    if(NOT EXISTS \"\${_ogmr_addon_src}\")
        message(FATAL_ERROR
            \"Built artifact not found for configuration '\${CMAKE_INSTALL_CONFIG_NAME}': \"
            \"'\${_ogmr_addon_src}'. Build that configuration before running cmake --install.\")
    endif()

    if(${_ogmr_check_companion})
        set(_ogmr_lib_src \"${_ogmr_companion_genex}\")
        if(NOT EXISTS \"\${_ogmr_lib_src}\")
            message(FATAL_ERROR
                \"Built companion library not found for configuration '\${CMAKE_INSTALL_CONFIG_NAME}': \"
                \"'\${_ogmr_lib_src}'. Build that configuration before running cmake --install.\")
        endif()
    endif()

    file(TO_CMAKE_PATH \"\$ENV{DESTDIR}\${CMAKE_INSTALL_PREFIX}/prebuilds\" _ogmr_prebuilds_root)
    file(TO_CMAKE_PATH \"\$ENV{DESTDIR}\${CMAKE_INSTALL_PREFIX}/${_ogmr_stage_dir}\" _ogmr_dest)
    cmake_path(NORMAL_PATH _ogmr_prebuilds_root)
    cmake_path(NORMAL_PATH _ogmr_dest)
    cmake_path(GET _ogmr_dest PARENT_PATH _ogmr_dest_parent)
    if(NOT _ogmr_dest_parent STREQUAL _ogmr_prebuilds_root)
        message(FATAL_ERROR
            \"Refusing to clean staging path '\${_ogmr_dest}': \"
            \"parent '\${_ogmr_dest_parent}' does not match '\${_ogmr_prebuilds_root}'.\")
    endif()
    if(IS_SYMLINK \"\${_ogmr_prebuilds_root}\")
        message(FATAL_ERROR
            \"Refusing to stage into symlinked prebuilds root '\${_ogmr_prebuilds_root}'.\")
    endif()
    if(EXISTS \"\${_ogmr_prebuilds_root}\" AND NOT IS_DIRECTORY \"\${_ogmr_prebuilds_root}\")
        message(FATAL_ERROR
            \"Refusing to stage into non-directory prebuilds root '\${_ogmr_prebuilds_root}'.\")
    endif()
    if(IS_SYMLINK \"\${_ogmr_dest}\")
        message(FATAL_ERROR
            \"Refusing to clean symlinked prebuild directory '\${_ogmr_dest}'.\")
    endif()
    if(EXISTS \"\${_ogmr_dest}\")
        if(NOT IS_DIRECTORY \"\${_ogmr_dest}\")
            message(FATAL_ERROR
                \"Refusing to clean non-directory prebuild path '\${_ogmr_dest}'.\")
        endif()
        file(REAL_PATH \"\${_ogmr_prebuilds_root}\" _ogmr_prebuilds_real)
        file(REAL_PATH \"\${_ogmr_dest}\" _ogmr_dest_real)
        get_filename_component(_ogmr_dest_real_parent \"\${_ogmr_dest_real}\" DIRECTORY)
        if(NOT _ogmr_dest_real_parent STREQUAL _ogmr_prebuilds_real)
            message(FATAL_ERROR
                \"Refusing to clean redirected/linked prebuild directory '\${_ogmr_dest}' \"
                \"(resolved parent '\${_ogmr_dest_real_parent}' != '\${_ogmr_prebuilds_real}').\")
        endif()
    endif()

    set(_ogmr_preflight_ok ON)

    file(MAKE_DIRECTORY \"\${_ogmr_dest}\")
    file(REAL_PATH \"\${_ogmr_dest}\" _ogmr_dest_abs)
    file(REMOVE
        \"\${_ogmr_dest_abs}/ogmr_node.node\"
        \"\${_ogmr_dest_abs}/ogmr.dll\"
        \"\${_ogmr_dest_abs}/libogmr.dll\"
    )
    string(REGEX REPLACE \"([][*?])\" \"[\\\\1]\" _ogmr_dest_abs_glob \"\${_ogmr_dest_abs}\")
    file(GLOB _ogmr_dest_entries LIST_DIRECTORIES false RELATIVE \"\${_ogmr_dest_abs}\" \"\${_ogmr_dest_abs_glob}/*\")
    foreach(_ogmr_entry IN LISTS _ogmr_dest_entries)
        if(_ogmr_entry MATCHES \"^libogmr((\\\\.[0-9]+)*\\\\.dylib|\\\\.so(\\\\.[0-9]+)*)\$\")
            file(REMOVE \"\${_ogmr_dest_abs}/\${_ogmr_entry}\")
        endif()
    endforeach()
")

# 4c. Reject unrecognized/unsupported install configurations without modifying prebuilds.
install(CODE "
    if(NOT _ogmr_preflight_ok)
        message(FATAL_ERROR
            \"Unrecognized or unsupported install configuration '\${CMAKE_INSTALL_CONFIG_NAME}'. \"
            \"Existing prebuilds were not modified.\")
    endif()
")

# 4d. Stage ogmr_node.node (preserving CMake RPATH rewriting on Unix).
install(TARGETS ogmr_node
    LIBRARY DESTINATION "${_ogmr_stage_dir}"
    RUNTIME DESTINATION "${_ogmr_stage_dir}"
)

# 4e. Stage the single exact companion runtime library for shared builds.
if(_ogmr_target_type STREQUAL "SHARED_LIBRARY")
    if(UNIX)
        # Stage the resolved real shared library directly under its runtime SONAME
        # (never a symlink, and no duplicate full-version copy) so npm pack preserves it.
        # file(INSTALL) prepends $ENV{DESTDIR} internally, so pass CMAKE_INSTALL_PREFIX only.
        install(CODE "
            set(_ogmr_target_file \"$<TARGET_FILE:${OGMR_NODE_TARGET}>\")
            set(_ogmr_runtime_name \"$<TARGET_SONAME_FILE_NAME:${OGMR_NODE_TARGET}>\")
            if(_ogmr_runtime_name)
                get_filename_component(_ogmr_runtime_name \"\${_ogmr_runtime_name}\" NAME)
            else()
                set(_ogmr_runtime_name \"$<TARGET_FILE_NAME:${OGMR_NODE_TARGET}>\")
            endif()
            file(REAL_PATH \"\${_ogmr_target_file}\" _ogmr_real_lib)
            file(INSTALL
                DESTINATION \"\${CMAKE_INSTALL_PREFIX}/${_ogmr_stage_dir}\"
                TYPE FILE
                PERMISSIONS
                    OWNER_READ OWNER_WRITE OWNER_EXECUTE
                    GROUP_READ GROUP_EXECUTE
                    WORLD_READ WORLD_EXECUTE
                RENAME \"\${_ogmr_runtime_name}\"
                FILES \"\${_ogmr_real_lib}\"
            )
        ")
    else()
        install(FILES "$<TARGET_FILE:${OGMR_NODE_TARGET}>"
            DESTINATION "${_ogmr_stage_dir}"
        )
    endif()
endif()

message(STATUS
    "ogmr_node: provider=${_ogmr_resolved_provider}, target=${OGMR_NODE_TARGET} (${_ogmr_target_type}), "
    "platform=${OGMR_NODE_PLATFORM_TAG}")
