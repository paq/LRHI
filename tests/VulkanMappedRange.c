// CPU-only check of the Vulkan range sent to the driver. Build with dead stripping
// so the other shim entry points need no Lean runtime or Vulkan loader.
#include "../native/vulkan.c"
#include <assert.h>

static VkMappedMemoryRange seen;
static int calls;
static VKAPI_ATTR VkResult VKAPI_CALL capture(VkDevice device, uint32_t n, const VkMappedMemoryRange* ranges) {
    (void)device;
    assert(n == 1);
    seen = ranges[0];
    ++calls;
    return VK_SUCCESS;
}

int main(void) {
    vk_device d = {0};
    d.limits.nonCoherentAtomSize = 64;
    vk_buffer b = {.allocation_size = 150, .noncoherent = true};
    d.vkFlushMappedMemoryRanges = capture;
    assert(vk_sync_range(&d, &b, 65, 3, true) == VK_SUCCESS);
    assert(seen.offset == 64 && seen.size == 64);
    d.vkInvalidateMappedMemoryRanges = capture;
    assert(vk_sync_range(&d, &b, 63, 65, false) == VK_SUCCESS);
    assert(seen.offset == 0 && seen.size == 128);
    assert(vk_sync_range(&d, &b, 140, 10, false) == VK_SUCCESS);
    assert(seen.offset == 128 && seen.size == VK_WHOLE_SIZE);
    assert(vk_sync_range(&d, &b, 0, 0, true) == VK_SUCCESS);
    b.noncoherent = false;
    assert(vk_sync_range(&d, &b, 0, 4, false) == VK_SUCCESS);
    assert(calls == 3);
}
