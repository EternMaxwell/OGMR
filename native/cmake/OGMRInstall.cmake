include(GNUInstallDirs)
include(CMakePackageConfigHelpers)

set(ogmr_package_dir "${CMAKE_INSTALL_LIBDIR}/cmake/OGMR")
set(ogmr_license_dir "${CMAKE_INSTALL_DATADIR}/licenses/ogmr")
target_include_directories(ogmr PUBLIC "$<INSTALL_INTERFACE:${CMAKE_INSTALL_INCLUDEDIR}>")
install(TARGETS ogmr EXPORT OGMRTargets
    RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}"
    LIBRARY DESTINATION "${CMAKE_INSTALL_LIBDIR}"
    ARCHIVE DESTINATION "${CMAKE_INSTALL_LIBDIR}"
)
install(FILES include/ogmr/ogmr.h DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}/ogmr")
install(FILES "${CMAKE_CURRENT_SOURCE_DIR}/LICENSE" DESTINATION "${ogmr_license_dir}")
install(FILES third_party/yyjson/LICENSE DESTINATION "${ogmr_license_dir}" RENAME LICENSE.yyjson)

configure_package_config_file(
    "${CMAKE_CURRENT_LIST_DIR}/OGMRConfig.cmake.in"
    "${CMAKE_CURRENT_BINARY_DIR}/OGMRConfig.cmake"
    INSTALL_DESTINATION "${ogmr_package_dir}"
)
write_basic_package_version_file(
    "${CMAKE_CURRENT_BINARY_DIR}/OGMRConfigVersion.cmake"
    VERSION "${PROJECT_VERSION}"
    COMPATIBILITY SameMajorVersion
)
install(EXPORT OGMRTargets NAMESPACE OGMR:: DESTINATION "${ogmr_package_dir}")
install(FILES
    "${CMAKE_CURRENT_BINARY_DIR}/OGMRConfig.cmake"
    "${CMAKE_CURRENT_BINARY_DIR}/OGMRConfigVersion.cmake"
    DESTINATION "${ogmr_package_dir}"
)
