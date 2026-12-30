cmake_minimum_required(VERSION 3.20)
project(ogmr_consumer LANGUAGES C CXX)

find_package(OGMR 1.0 CONFIG REQUIRED)
get_target_property(ogmr_type OGMR::ogmr TYPE)

add_executable(ogmr_consumer_c main.c)
set_target_properties(ogmr_consumer_c PROPERTIES
    C_STANDARD 11 C_STANDARD_REQUIRED ON C_EXTENSIONS OFF
)
if(ogmr_type STREQUAL "STATIC_LIBRARY")
    # Compile as C11, then link the C++ runtime using the C++ driver.
    set_property(TARGET ogmr_consumer_c PROPERTY LINKER_LANGUAGE CXX)
endif()

add_executable(ogmr_consumer_cpp main.cpp)
set_target_properties(ogmr_consumer_cpp PROPERTIES
    CXX_STANDARD 23 CXX_STANDARD_REQUIRED ON CXX_EXTENSIONS OFF
)

enable_testing()
foreach(consumer IN ITEMS ogmr_consumer_c ogmr_consumer_cpp)
    target_link_libraries(${consumer} PRIVATE OGMR::ogmr)
    if(WIN32 AND ogmr_type STREQUAL "SHARED_LIBRARY")
        # Keep parallel builds from copying the DLL to the same destination.
        set_property(TARGET ${consumer} PROPERTY RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/${consumer}")
        add_custom_command(TARGET ${consumer} POST_BUILD
            COMMAND "${CMAKE_COMMAND}" -E copy_if_different
                "$<TARGET_FILE:OGMR::ogmr>" "$<TARGET_FILE_DIR:${consumer}>"
            VERBATIM
        )
    endif()
    add_test(NAME ${consumer} COMMAND ${consumer})
endforeach()
