if(OGMR_CHECK_EXPORTS AND OGMR_BUILD_SHARED)
    get_filename_component(ogmr_linker_dir "${CMAKE_LINKER}" DIRECTORY)
    add_test(NAME ogmr_check_exports
        COMMAND "${CMAKE_COMMAND}"
            "-DOGMR_LIBRARY=$<TARGET_FILE:ogmr>"
            "-DOGMR_HEADER=${CMAKE_CURRENT_SOURCE_DIR}/include/ogmr/ogmr.h"
            "-DOGMR_SYSTEM_NAME=${CMAKE_SYSTEM_NAME}"
            "-DOGMR_LINKER_DIR=${ogmr_linker_dir}"
            "-DCMAKE_NM=${CMAKE_NM}"
            -P "${CMAKE_CURRENT_LIST_DIR}/CheckExports.cmake"
    )
endif()

set(ogmr_have_lake OFF)
if(OGMR_LAKE_EXE AND EXISTS "${OGMR_LAKE_EXE}" AND NOT IS_DIRECTORY "${OGMR_LAKE_EXE}"
   AND OGMR_FORMAL_DIR AND EXISTS "${OGMR_FORMAL_DIR}/lakefile.toml")
    set(ogmr_have_lake ON)
endif()

if(OGMR_CHECK_SPECGEN_FRESHNESS)
    if(NOT ogmr_have_lake OR NOT OGMR_SPEC_DIR OR NOT IS_DIRECTORY "${OGMR_SPEC_DIR}")
        message(FATAL_ERROR
            "OGMR_CHECK_SPECGEN_FRESHNESS requires OGMR_LAKE_EXE, "
            "OGMR_FORMAL_DIR/lakefile.toml and an existing OGMR_SPEC_DIR. "
            "Got '${OGMR_LAKE_EXE}', '${OGMR_FORMAL_DIR}', '${OGMR_SPEC_DIR}'.")
    endif()
    set(ogmr_spec_command
        "${OGMR_LAKE_EXE}" exe ogmr_spec_gen --check
        --formal-dir "${OGMR_FORMAL_DIR}"
        --spec-dir "${OGMR_SPEC_DIR}"
        --ogmr-h "${CMAKE_CURRENT_SOURCE_DIR}/include/ogmr/ogmr.h"
        --abi-c-out "${CMAKE_CURRENT_SOURCE_DIR}/tests/ogmr_abi_check.c"
    )
    add_custom_target(ogmr_spec_gen_freshness ALL
        COMMAND ${ogmr_spec_command}
        WORKING_DIRECTORY "${OGMR_FORMAL_DIR}"
        COMMENT "Checking generated specifications, public header and ABI checks"
        VERBATIM
    )
    if(OGMR_BUILD_TESTS)
        add_test(NAME ogmr_spec_gen_freshness
            COMMAND ${ogmr_spec_command}
            WORKING_DIRECTORY "${OGMR_FORMAL_DIR}"
        )
    endif()
endif()

# Only a validated provider can supply a default path to the tests.
set(ogmr_resolved_oracle_provider "")
if(NOT OGMR_BUILD_TESTS OR OGMR_EFFECTIVE_ORACLE_MODE STREQUAL "OFF")
    return()
endif()

# AUTO prefers an explicit executable and otherwise lets Lake resolve the path.
set(ogmr_provider "${OGMR_ORACLE_PROVIDER}")
if(ogmr_provider STREQUAL "AUTO")
    if(OGMR_VERIFY_EXE)
        set(ogmr_provider PREBUILT)
    else()
        set(ogmr_provider LAKE)
    endif()
endif()
if(ogmr_provider STREQUAL "LAKE" AND ogmr_have_lake)
    set(ogmr_resolved_oracle_provider LAKE)
    set(ogmr_oracle_path_file "${CMAKE_CURRENT_BINARY_DIR}/ogmr_verify_path.txt")
    add_custom_target(ogmr_verify_oracle
        COMMAND "${CMAKE_COMMAND}"
            "-DOGMR_LAKE_EXE=${OGMR_LAKE_EXE}"
            "-DOGMR_FORMAL_DIR=${OGMR_FORMAL_DIR}"
            "-DOGMR_ORACLE_PATH_FILE=${ogmr_oracle_path_file}"
            -P "${CMAKE_CURRENT_LIST_DIR}/QueryLakeOracle.cmake"
        BYPRODUCTS "${ogmr_oracle_path_file}"
        COMMENT "Resolving the Lean differential oracle with Lake"
        VERBATIM
    )
    if(TARGET ogmr_spec_gen_freshness)
        add_dependencies(ogmr_verify_oracle ogmr_spec_gen_freshness)
    endif()
elseif(ogmr_provider STREQUAL "PREBUILT" AND OGMR_VERIFY_EXE
       AND EXISTS "${OGMR_VERIFY_EXE}" AND NOT IS_DIRECTORY "${OGMR_VERIFY_EXE}")
    set(ogmr_resolved_oracle_provider PREBUILT)
    message(STATUS "OGMR using prebuilt oracle '${OGMR_VERIFY_EXE}'")
elseif(OGMR_EFFECTIVE_ORACLE_MODE STREQUAL "REQUIRED")
    message(FATAL_ERROR
        "OGMR_ORACLE_MODE=REQUIRED has no usable ${ogmr_provider} oracle. "
        "LAKE needs OGMR_LAKE_EXE and OGMR_FORMAL_DIR/lakefile.toml. "
        "PREBUILT needs an existing OGMR_VERIFY_EXE.")
else()
    message(STATUS "OGMR optional ${ogmr_provider} oracle unavailable at configure time")
endif()
