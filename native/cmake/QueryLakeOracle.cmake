cmake_minimum_required(VERSION 3.20)

execute_process(
    COMMAND "${OGMR_LAKE_EXE}" query ogmr_verify
    WORKING_DIRECTORY "${OGMR_FORMAL_DIR}"
    RESULT_VARIABLE result
    OUTPUT_VARIABLE oracle
    OUTPUT_STRIP_TRAILING_WHITESPACE
    ENCODING UTF-8
)
if(NOT result STREQUAL "0" OR oracle STREQUAL "" OR oracle MATCHES "[\r\n]")
    message(FATAL_ERROR "lake query ogmr_verify failed or returned an invalid path (${result}) '${oracle}'")
endif()
get_filename_component(oracle "${oracle}" ABSOLUTE BASE_DIR "${OGMR_FORMAL_DIR}")
if(NOT EXISTS "${oracle}" OR IS_DIRECTORY "${oracle}")
    message(FATAL_ERROR "lake query ogmr_verify did not resolve to a file at '${oracle}'")
endif()
file(WRITE "${OGMR_ORACLE_PATH_FILE}" "${oracle}\n")
