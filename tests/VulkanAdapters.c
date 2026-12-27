// Simulate a hot-plug between the count and enumeration calls.
#include "../native/vulkan.c"
#include <assert.h>

static int calls;
static VKAPI_ATTR VkResult VKAPI_CALL enumerate(VkInstance instance, uint32_t* count, VkPhysicalDevice* devices) {
    assert(!instance);
    ++calls;
    if (!devices) {
        *count = calls == 1 ? 1 : 20;
        return VK_SUCCESS;
    }
    if (*count == 1) return VK_INCOMPLETE;
    assert(*count == 20);
    devices[19] = (VkPhysicalDevice)(uintptr_t)20;
    return VK_SUCCESS;
}

int main(void) {
    vk_device d = {0};
    d.vkEnumeratePhysicalDevices = enumerate;
    VkPhysicalDevice* devices = NULL;
    uint32_t count = 0;
    assert(vk_adapters(&d, &count, &devices) == VK_SUCCESS);
    assert(count == 20 && calls == 4 && (uintptr_t)devices[19] == 20);
    free(devices);
}
