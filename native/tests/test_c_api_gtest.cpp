#include "ogmr/ogmr.h"

#include <gtest/gtest.h>

#include <cstddef>

extern "C" {
int c_test_abi_info_and_defaults(void);
int c_test_error_codes_and_validation(void);
int c_test_full_descriptor_compose_and_run(size_t* outAllocCalls);
int c_test_bridge_and_loosened_limits(void);
int c_test_userdata_destroy_lifecycle(void);
int c_test_allocator_destroy_lifecycle(void);
}

TEST(CApi, AbiInfoAndDefaultSafetyLimits) {
    EXPECT_EQ(c_test_abi_info_and_defaults(), 0);
}

TEST(CApi, ErrorCodesAndValidationSemantics) {
    EXPECT_EQ(c_test_error_codes_and_validation(), 0);
}

TEST(CApi, FullDescriptorComposeCarriersModifiersAndZeroLeaks) {
    size_t allocCalls = 0;
    EXPECT_EQ(c_test_full_descriptor_compose_and_run(&allocCalls), 0);
    EXPECT_GT(allocCalls, 0u);
}

TEST(CApi, StructuredBridgeAndLoosenedSafetyLimits) {
    EXPECT_EQ(c_test_bridge_and_loosened_limits(), 0);
}

TEST(CApi, AdapterUserdataDestroyLifecycle) {
    EXPECT_EQ(c_test_userdata_destroy_lifecycle(), 0);
}

TEST(CApi, AllocatorUserdataDestroyLifecycle) {
    EXPECT_EQ(c_test_allocator_destroy_lifecycle(), 0);
}
