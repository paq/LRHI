// Delayed and out-of-order display reports must map to the correct queue points.
#include "../native/vulkan.c"
#include <assert.h>

static VKAPI_ATTR VkResult VKAPI_CALL reports(VkDevice device, VkSwapchainKHR chain,
                                               uint32_t* count, VkPastPresentationTimingGOOGLE* records) {
    assert(!device && chain && *count >= 3);
    *count = 3;
    records[0] = (VkPastPresentationTimingGOOGLE){.presentID = 2, .actualPresentTime = 1002};
    records[1] = (VkPastPresentationTimingGOOGLE){.presentID = 1, .actualPresentTime = 1001};
    records[2] = (VkPastPresentationTimingGOOGLE){.presentID = 3, .actualPresentTime = 1003};
    return VK_SUCCESS;
}
static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL lookup(VkDevice device, const char* name) {
    assert(!device && !strcmp(name, "vkGetPastPresentationTimingGOOGLE"));
    return (PFN_vkVoidFunction)reports;
}
int main(void) {
    vk_device d = {0};
    d.vkGetDeviceProcAddr = lookup;
    d.display_timing = true;
    vk_swapchain s = {.swapchain = (VkSwapchainKHR)(uintptr_t)1};
    s.history[1] = (lrhi_present_record){.id = 1, .point = 7};
    s.history[2] = (lrhi_present_record){.id = 2, .point = 10};
    s.history[3] = (lrhi_present_record){.id = 3 + LRHI_HISTORY, .point = 90};
    vk_display_feedback(&d, &s);
    assert(s.history[1].point == 7 && s.history[1].time == 1001);
    assert(s.history[2].point == 10 && s.history[2].time == 1002);
    assert(s.history[3].time == LRHI_UNKNOWN);
}
