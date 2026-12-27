// Exercise the validation callback without linking a Vulkan loader.
// Use the dead-stripping flags from VulkanMappedRange.c.
#include "../native/vulkan.c"
#include <assert.h>

int main(void) {
    vk_device d = {0};
    uint64_t counts[3] = {0};
    assert(vk_validation_snapshot(&d, counts) == LRHI_VALIDATION_OFF);
    d.messenger = (VkDebugUtilsMessengerEXT)(uintptr_t)1;
    assert(vk_validation_snapshot(&d, counts) == LRHI_VALIDATION_SUPPORTED);
    assert(!counts[0] && !counts[1] && !counts[2]);
    VkDebugUtilsMessengerCallbackDataEXT data = {.pMessage = "diagnostic"};
    vk_message(VK_DEBUG_UTILS_MESSAGE_SEVERITY_WARNING_BIT_EXT, 0, &data, &d);
    assert(d.messages[0].level == 1 && d.validation_counts[2] == 0);
    vk_message(VK_DEBUG_UTILS_MESSAGE_SEVERITY_ERROR_BIT_EXT, 0, &data, &d);
    assert(d.messages[1].level == 2 && d.validation_counts[2] == 1);
    data.pMessage = "new";
    for (unsigned i = 0; i < 63; ++i)
        vk_message(VK_DEBUG_UTILS_MESSAGE_SEVERITY_INFO_BIT_EXT, 0, &data, &d);
    assert(d.message_count == 65 && d.validation_counts[2] == 1);
    assert(vk_validation_snapshot(&d, counts) == LRHI_VALIDATION_SUPPORTED);
    assert(counts[0] == 63 && counts[1] == 1 && counts[2] == 1);
    assert(d.messages[0].level == 0 && !strcmp(d.messages[0].text, "new"));
    assert(d.messages[1].level == 2 && !strcmp(d.messages[1].text, "diagnostic"));
}
