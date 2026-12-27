#include "../native/vulkan.c"
#include <assert.h>

int main(void) {
    VkPhysicalDeviceProperties props = {.vendorID = 5, .deviceID = 7, .pipelineCacheUUID = {1, 2, 3}};
    VkPipelineCacheHeaderVersionOne h = {.headerSize = sizeof(h),
        .headerVersion = VK_PIPELINE_CACHE_HEADER_VERSION_ONE,
        .vendorID = 5, .deviceID = 7, .pipelineCacheUUID = {1, 2, 3}};
    assert(vk_cache_matches(&props, &h, sizeof(h)));
    assert(!vk_cache_matches(&props, &h, sizeof(h) - 1));
    h.deviceID++;
    assert(!vk_cache_matches(&props, &h, sizeof(h)));
    h.deviceID--;
    h.pipelineCacheUUID[15]++;
    assert(!vk_cache_matches(&props, &h, sizeof(h)));
    return 0;
}
